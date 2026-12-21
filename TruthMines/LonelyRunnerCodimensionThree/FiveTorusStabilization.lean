import TruthMines.LonelyRunnerCodimensionThree.OneShiftedThreeRunners

set_option autoImplicit false

/-!
# Master Rational Five-Form Dichotomy Below `1 / 4`

This module proves the rational `5`-form classification engine (`fiveFormDichotomy_all`) used by
`TopBandStabilization.lean` to classify proper no-free-coordinate `2`-dimensional subtori of
`(ℝ/ℤ)^5` below `1 / 4` (settling the subtorus formulation of V. Bonfioli's Conjecture 6,
`doi:10.5281/zenodo.24357912`, Nov 2026, Section 7, at `n = 5`) and deduce full `n ≥ 4`
codimension-`3` spectrum stabilization on `(1 / 4, 1 / 2]`:

1. **Signed Coordinate Permutations (`IsSignedCoordPerm`, Section 1)**:
   Hyperoctahedral (`B_n`) invariance of subtorus dimension (`isSubtorusOfDim_of_isSignedCoordPerm`),
   maximum loneliness (`subtorusMaxLoneliness_of_isSignedCoordPerm`), and center distance
   (`subtorusCenterDist_of_isSignedCoordPerm`).
2. **Five-Form Symmetries, Diamond-Segment Witnesses, and `B_2`-Extension Equivalences (Section 2)**:
   Sign and swap symmetries of `fiveFormSubtorus α β cu cw`, convex diamond-box segment criterion
   (`exists_witness_of_diamond_segment`), and explicit `GL_2(ℚ)` equivalences with
   `b2ExtSubtorus a' b'` for the five sub-quarter families `F1 (1, 1, 2p, 2q)` (`2 ∣ p + q`,
   `fiveForm_b2Ext_F1`), `F2 (1/2, 1/2, 2p, 2q)` (`fiveForm_b2Ext_F2`), `F3a (4m, 1, 1, 0)`
   (`fiveForm_b2Ext_F3a`), `F3b (1, 4m, 3/2, 1/2)` (`fiveForm_b2Ext_F3b`), and `F4 (2m, 1/2, 1/2, 0)`
   (`fiveForm_b2Ext_F4`).
3. **Master Rational Five-Form Dichotomy (`fiveFormDichotomy_all`, Section 3)**:
   For all `α ≠ 0`, `β ≠ 0`, and `(c_u, c_w) ≠ (0, 0)` in `ℚ`, `FiveFormDichotomy α β cu cw` holds
   (split across Case A `cu = 0 ∨ cw = 0` in `fiveFormDichotomy_of_zero_coeff`, Case B
   `2α ∉ ℤ ∨ 2β ∉ ℤ` in `fiveFormDichotomy_caseB`, and Case C `α = A/2, β = B/2` in
   `fiveFormDichotomy_caseC`): either there exists `(u, w) ∈ ℝ^2` where all five coordinates of
   `fiveFormVec α β cu cw u w` have torus distance `≥ 1 / 4`, or `fiveFormSubtorus α β cu cw` is a
   signed coordinate permutation of `b2ExtSubtorus a b` for some `(a, b) ∈ ℤ^2 \ {(0, 0)}`.
-/

namespace TruthMines.LonelyRunnerCodimensionThree

open TruthMines.LonelyRunnerSpectralGap
open scoped BigOperators Matrix

/-! ### Section 1: Signed Coordinate Permutations and Subtorus Invariance -/

/-- Action of a signed coordinate permutation `(σ, ε)` (`ε i ∈ {1, -1}`) on `ℝ^n`. -/
noncomputable def signedPermVec {n : ℕ} (σ : Fin n ≃ Fin n) (ε : Fin n → ℤ)
    (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ (ε i : ℝ) * x (σ i)

/-- Two subsets `U, V ⊆ ℝ^n` are related by a signed coordinate permutation (`B_n` hyperoctahedral
symmetry of the torus `(ℝ/ℤ)^n`). -/
def IsSignedCoordPerm {n : ℕ} (U V : Set (Fin n → ℝ)) : Prop :=
  ∃ (σ : Fin n ≃ Fin n) (ε : Fin n → ℤ),
    (∀ i : Fin n, ε i = 1 ∨ ε i = -1) ∧
    U = {x | signedPermVec σ ε x ∈ V}

lemma signedPermVec_inv {n : ℕ} (σ : Fin n ≃ Fin n) (ε : Fin n → ℤ)
    (hε : ∀ i : Fin n, ε i = 1 ∨ ε i = -1) (x : Fin n → ℝ) :
    signedPermVec σ.symm (fun j ↦ ε (σ.symm j)) (signedPermVec σ ε x) = x := by
  ext j
  dsimp [signedPermVec]
  rw [σ.apply_symm_apply]
  rcases hε (σ.symm j) with h1 | hm1
  · simp [h1]
  · simp [hm1]

lemma signedPermVec_inv_right {n : ℕ} (σ : Fin n ≃ Fin n) (ε : Fin n → ℤ)
    (hε : ∀ i : Fin n, ε i = 1 ∨ ε i = -1) (y : Fin n → ℝ) :
    signedPermVec σ ε (signedPermVec σ.symm (fun j ↦ ε (σ.symm j)) y) = y := by
  ext i
  dsimp [signedPermVec]
  rw [σ.symm_apply_apply]
  rcases hε i with h1 | hm1
  · simp [h1]
  · simp [hm1]

lemma isSignedCoordPerm_refl {n : ℕ} (U : Set (Fin n → ℝ)) : IsSignedCoordPerm U U := by
  refine ⟨Equiv.refl _, fun _ ↦ 1, fun _ ↦ Or.inl rfl, ?_⟩
  ext x
  have hx : signedPermVec (Equiv.refl (Fin n)) (fun _ ↦ 1) x = x := by
    ext i; simp [signedPermVec]
  change x ∈ U ↔ signedPermVec (Equiv.refl (Fin n)) (fun _ ↦ 1) x ∈ U
  rw [hx]

lemma isSignedCoordPerm_symm {n : ℕ} {U V : Set (Fin n → ℝ)} (h : IsSignedCoordPerm U V) :
    IsSignedCoordPerm V U := by
  rcases h with ⟨σ, ε, hε, hU⟩
  refine ⟨σ.symm, fun j ↦ ε (σ.symm j), fun j ↦ hε (σ.symm j), ?_⟩
  ext y
  change y ∈ V ↔ signedPermVec σ.symm (fun j ↦ ε (σ.symm j)) y ∈ U
  rw [hU]
  change y ∈ V ↔ signedPermVec σ ε (signedPermVec σ.symm (fun j ↦ ε (σ.symm j)) y) ∈ V
  rw [signedPermVec_inv_right σ ε hε y]

lemma isSignedCoordPerm_trans {n : ℕ} {U V W : Set (Fin n → ℝ)}
    (h₁ : IsSignedCoordPerm U V) (h₂ : IsSignedCoordPerm V W) :
    IsSignedCoordPerm U W := by
  rcases h₁ with ⟨σ₁, ε₁, hε₁, hU⟩
  rcases h₂ with ⟨σ₂, ε₂, hε₂, hV⟩
  refine ⟨σ₂.trans σ₁, fun i ↦ ε₂ i * ε₁ (σ₂ i), fun i ↦ ?_, ?_⟩
  · rcases hε₂ i with h | h <;> rcases hε₁ (σ₂ i) with h' | h' <;> simp [h, h']
  · ext x
    rw [hU, hV]
    change signedPermVec σ₂ ε₂ (signedPermVec σ₁ ε₁ x) ∈ W ↔
      signedPermVec (σ₂.trans σ₁) (fun i ↦ ε₂ i * ε₁ (σ₂ i)) x ∈ W
    have heq : signedPermVec σ₂ ε₂ (signedPermVec σ₁ ε₁ x) =
        signedPermVec (σ₂.trans σ₁) (fun i ↦ ε₂ i * ε₁ (σ₂ i)) x := by
      ext i; dsimp [signedPermVec]; push_cast; ring
    rw [heq]

lemma distInt_signedPermVec {n : ℕ} (σ : Fin n ≃ Fin n) (ε : Fin n → ℤ)
    (hε : ∀ i : Fin n, ε i = 1 ∨ ε i = -1) (x : Fin n → ℝ) (i : Fin n) :
    distInt (signedPermVec σ ε x i) = distInt (x (σ i)) := by
  dsimp [signedPermVec]
  rcases hε i with h1 | hm1
  · simp [h1]
  · rw [hm1]; push_cast; rw [neg_one_mul, distInt_neg]

lemma pointLoneliness_signedPermVec {n : ℕ} (σ : Fin n ≃ Fin n) (ε : Fin n → ℤ)
    (hε : ∀ i : Fin n, ε i = 1 ∨ ε i = -1) (x : Fin n → ℝ) :
    pointLoneliness (signedPermVec σ ε x) = pointLoneliness x := by
  cases n with
  | zero => simp [pointLoneliness]
  | succ m =>
    have hm : 0 < m + 1 := Nat.succ_pos m
    apply le_antisymm
    · rw [le_pointLoneliness_iff hm]
      intro j
      have h := pointLoneliness_le (signedPermVec σ ε x) (σ.symm j)
      rw [distInt_signedPermVec σ ε hε x (σ.symm j), σ.apply_symm_apply] at h
      exact h
    · rw [le_pointLoneliness_iff hm]
      intro i
      rw [distInt_signedPermVec σ ε hε x i]
      exact pointLoneliness_le x (σ i)

lemma isSubtorusOfDim_of_isSignedCoordPerm {k n : ℕ} {U V : Set (Fin n → ℝ)}
    (hperm : IsSignedCoordPerm U V) (hV : IsSubtorusOfDim k n V) :
    IsSubtorusOfDim k n U := by
  rcases hperm with ⟨σ, ε, hε, rfl⟩
  rcases hV with ⟨u, hli, rfl⟩
  let u' : Fin k → Fin n → ℤ := fun r j ↦ ε (σ.symm j) * u r (σ.symm j)
  refine ⟨u', ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff] at hli ⊢
    intro g hg
    apply hli g
    ext i
    have hi := congrArg (fun f ↦ f (σ i)) hg
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    have hε_nz : (ε i : ℝ) ≠ 0 := by
      rcases hε i with h1 | hm1
      · rw [h1]; norm_num
      · rw [hm1]; norm_num
    apply mul_left_cancel₀ hε_nz
    rw [mul_zero, ← hi]
    dsimp [u']
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [σ.symm_apply_apply]
    rcases hε i with h1 | hm1
    · rw [h1]; push_cast; ring
    · rw [hm1]; push_cast; ring
  · ext x
    change signedPermVec σ ε x ∈ subtorusFromGenerators u ↔ x ∈ subtorusFromGenerators u'
    simp only [subtorusFromGenerators, Set.mem_ofPred]
    constructor
    · rintro ⟨α, z, hαz⟩
      refine ⟨α, fun j ↦ ε (σ.symm j) * z (σ.symm j), fun j ↦ ?_⟩
      have h := hαz (σ.symm j)
      dsimp [signedPermVec] at h
      rw [σ.apply_symm_apply] at h
      have hmul := congrArg (fun t ↦ (ε (σ.symm j) : ℝ) * t) h
      have h1 : (ε (σ.symm j) : ℝ) * ((ε (σ.symm j) : ℝ) * x j) = x j := by
        rcases hε (σ.symm j) with h' | h'
        · rw [h']; push_cast; ring
        · rw [h']; push_cast; ring
      rw [h1] at hmul
      rw [hmul]
      dsimp [u']
      push_cast
      rw [mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    · rintro ⟨α, z, hαz⟩
      refine ⟨α, fun i ↦ ε i * z (σ i), fun i ↦ ?_⟩
      dsimp [signedPermVec]
      rw [hαz (σ i)]
      dsimp [u']
      rw [σ.symm_apply_apply]
      push_cast
      rw [mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rcases hε i with h' | h'
      · rw [h']; push_cast; ring
      · rw [h']; push_cast; ring

lemma subtorusMaxLoneliness_of_isSignedCoordPerm {n : ℕ} {U V : Set (Fin n → ℝ)}
    (hperm : IsSignedCoordPerm U V) :
    subtorusMaxLoneliness U = subtorusMaxLoneliness V := by
  rcases hperm with ⟨σ, ε, hε, rfl⟩
  have himg : (pointLoneliness '' {x | signedPermVec σ ε x ∈ V}) = (pointLoneliness '' V) := by
    ext r
    simp only [Set.mem_image, Set.mem_ofPred]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨signedPermVec σ ε x, hx, pointLoneliness_signedPermVec σ ε hε x⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨signedPermVec σ.symm (fun j ↦ ε (σ.symm j)) y, ?_, ?_⟩
      · rwa [signedPermVec_inv_right σ ε hε y]
      · have h := pointLoneliness_signedPermVec σ ε hε
          (signedPermVec σ.symm (fun j ↦ ε (σ.symm j)) y)
        rw [signedPermVec_inv_right σ ε hε y] at h
        exact h.symm
  unfold subtorusMaxLoneliness
  rw [himg]

lemma subtorusCenterDist_of_isSignedCoordPerm {k n : ℕ} {U V : Set (Fin n → ℝ)}
    (hperm : IsSignedCoordPerm U V) (hV : IsSubtorusOfDim k n V) :
    subtorusCenterDist U = subtorusCenterDist V := by
  have hU := isSubtorusOfDim_of_isSignedCoordPerm hperm hV
  rw [subtorusCenterDist_eq_half_sub_maxLoneliness hU,
    subtorusCenterDist_eq_half_sub_maxLoneliness hV,
    subtorusMaxLoneliness_of_isSignedCoordPerm hperm]

/-! ### Section 2: Rational Five-Form Subtori, Symmetries, Diamond-Box Segments, and `B_2` Equivalences -/

/-- The `5`-coordinate linear form vector
`((w - u) / 2, (w + u) / 2, α u, β w, c_u u + c_w w)` on `ℝ^2`. -/
noncomputable def fiveFormVec (α β cu cw : ℚ) (u w : ℝ) : Fin 5 → ℝ :=
  ![(w - u) / 2, (w + u) / 2, (α : ℝ) * u, (β : ℝ) * w, (cu : ℝ) * u + (cw : ℝ) * w]

/-- The `2`-dimensional subtorus of `ℝ^5` parametrized by `fiveFormVec α β cu cw` modulo `ℤ^5`. -/
def fiveFormSubtorus (α β cu cw : ℚ) : Set (Fin 5 → ℝ) :=
  {x | ∃ (u w : ℝ) (z : Fin 5 → ℤ), ∀ i : Fin 5, x i = fiveFormVec α β cu cw u w i + (z i : ℝ)}

/-- Unified dichotomy conclusion for a `5`-form parameter tuple `(α, β, cu, cw)`: either there is a
point `(u, w) ∈ ℝ^2` where all five forms have torus distance `≥ 1 / 4`, or `fiveFormSubtorus` is a
signed coordinate permutation of `b2ExtSubtorus a b` for some `(a, b) ≠ (0, 0)`. -/
def FiveFormDichotomy (α β cu cw : ℚ) : Prop :=
  (∃ u w : ℝ, ∀ i : Fin 5, 1 / 4 ≤ distInt (fiveFormVec α β cu cw u w i)) ∨
  (∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ IsSignedCoordPerm (fiveFormSubtorus α β cu cw) (b2ExtSubtorus a b))

lemma fiveFormSubtorus_neg_u (α β cu cw : ℚ) :
    IsSignedCoordPerm (fiveFormSubtorus α β cu cw) (fiveFormSubtorus α β (-cu) cw) := by
  let σ : Fin 5 ≃ Fin 5 := Equiv.swap 0 1
  let ε : Fin 5 → ℤ := ![1, 1, -1, 1, 1]
  have hε : ∀ i : Fin 5, ε i = 1 ∨ ε i = -1 := by
    intro i; fin_cases i <;> decide
  refine ⟨σ, ε, hε, ?_⟩
  ext x
  simp only [Set.mem_ofPred, fiveFormSubtorus]
  constructor
  · rintro ⟨u, w, z, hxz⟩
    refine ⟨-u, w, fun i ↦ ε i * z (σ i), fun i ↦ ?_⟩
    dsimp [signedPermVec]
    rw [hxz (σ i)]
    fin_cases i <;>
      (simp [σ, ε, Equiv.swap_apply_def, fiveFormVec]; try ring)
  · rintro ⟨u, w, z, hxz⟩
    refine ⟨-u, w, fun j ↦ ε (σ.symm j) * z (σ.symm j), fun j ↦ ?_⟩
    have h := hxz (σ.symm j)
    dsimp [signedPermVec] at h
    rw [σ.apply_symm_apply] at h
    fin_cases j <;>
      (simp [σ, ε, Equiv.swap_apply_def, fiveFormVec] at h ⊢; linarith)

lemma fiveFormSubtorus_neg_w (α β cu cw : ℚ) :
    IsSignedCoordPerm (fiveFormSubtorus α β cu cw) (fiveFormSubtorus α β cu (-cw)) := by
  let σ : Fin 5 ≃ Fin 5 := Equiv.swap 0 1
  let ε : Fin 5 → ℤ := ![-1, -1, 1, -1, 1]
  have hε : ∀ i : Fin 5, ε i = 1 ∨ ε i = -1 := by
    intro i; fin_cases i <;> decide
  refine ⟨σ, ε, hε, ?_⟩
  ext x
  simp only [Set.mem_ofPred, fiveFormSubtorus]
  constructor
  · rintro ⟨u, w, z, hxz⟩
    refine ⟨u, -w, fun i ↦ ε i * z (σ i), fun i ↦ ?_⟩
    dsimp [signedPermVec]
    rw [hxz (σ i)]
    fin_cases i <;>
      (simp [σ, ε, Equiv.swap_apply_def, fiveFormVec]; try ring)
  · rintro ⟨u, w, z, hxz⟩
    refine ⟨u, -w, fun j ↦ ε (σ.symm j) * z (σ.symm j), fun j ↦ ?_⟩
    have h := hxz (σ.symm j)
    dsimp [signedPermVec] at h
    rw [σ.apply_symm_apply] at h
    fin_cases j <;>
      (simp [σ, ε, Equiv.swap_apply_def, fiveFormVec] at h ⊢; linarith)

lemma fiveFormSubtorus_neg_f4 (α β cu cw : ℚ) :
    IsSignedCoordPerm (fiveFormSubtorus α β cu cw) (fiveFormSubtorus α β (-cu) (-cw)) := by
  let σ : Fin 5 ≃ Fin 5 := Equiv.refl _
  let ε : Fin 5 → ℤ := ![1, 1, 1, 1, -1]
  have hε : ∀ i : Fin 5, ε i = 1 ∨ ε i = -1 := by
    intro i; fin_cases i <;> decide
  refine ⟨σ, ε, hε, ?_⟩
  ext x
  simp only [Set.mem_ofPred, fiveFormSubtorus]
  constructor
  · rintro ⟨u, w, z, hxz⟩
    refine ⟨u, w, fun i ↦ ε i * z i, fun i ↦ ?_⟩
    dsimp [signedPermVec, σ]
    rw [hxz i]
    fin_cases i <;>
      (simp [ε, fiveFormVec]; try ring)
  · rintro ⟨u, w, z, hxz⟩
    refine ⟨u, w, fun i ↦ ε i * z i, fun i ↦ ?_⟩
    have h := hxz i
    dsimp [signedPermVec, σ] at h
    fin_cases i <;>
      (simp [ε, fiveFormVec] at h ⊢; linarith)

lemma fiveFormSubtorus_swap (α β cu cw : ℚ) :
    IsSignedCoordPerm (fiveFormSubtorus α β cu cw) (fiveFormSubtorus β α cw cu) := by
  let σ : Fin 5 ≃ Fin 5 := Equiv.swap 2 3
  let ε : Fin 5 → ℤ := ![-1, 1, 1, 1, 1]
  have hε : ∀ i : Fin 5, ε i = 1 ∨ ε i = -1 := by
    intro i; fin_cases i <;> decide
  refine ⟨σ, ε, hε, ?_⟩
  ext x
  simp only [Set.mem_ofPred, fiveFormSubtorus]
  constructor
  · rintro ⟨u, w, z, hxz⟩
    refine ⟨w, u, fun i ↦ ε i * z (σ i), fun i ↦ ?_⟩
    dsimp [signedPermVec]
    rw [hxz (σ i)]
    fin_cases i <;>
      (simp [σ, ε, Equiv.swap_apply_def, fiveFormVec]; try ring)
  · rintro ⟨u, w, z, hxz⟩
    refine ⟨w, u, fun j ↦ ε (σ.symm j) * z (σ.symm j), fun j ↦ ?_⟩
    have h := hxz (σ.symm j)
    dsimp [signedPermVec] at h
    rw [σ.apply_symm_apply] at h
    fin_cases j <;>
      (simp [σ, ε, Equiv.swap_apply_def, fiveFormVec] at h ⊢; linarith)

lemma fiveFormDichotomy_of_neg_u {α β cu cw : ℚ} (h : FiveFormDichotomy α β (-cu) cw) :
    FiveFormDichotomy α β cu cw := by
  rcases h with ⟨u, w, huw⟩ | ⟨a, b, hab, hperm⟩
  · left
    refine ⟨-u, w, fun i ↦ ?_⟩
    fin_cases i
    · have h1 := huw 1
      have heq : (w - -u) / 2 = (w + u) / 2 := by ring
      dsimp [fiveFormVec] at h1 ⊢; rwa [heq]
    · have h0 := huw 0
      have heq : (w + -u) / 2 = (w - u) / 2 := by ring
      dsimp [fiveFormVec] at h0 ⊢; rwa [heq]
    · have h2 := huw 2
      dsimp [fiveFormVec] at h2 ⊢
      have heq : (α : ℝ) * (-u) = -((α : ℝ) * u) := by ring
      rwa [heq, distInt_neg]
    · exact huw 3
    · have h4 := huw 4
      dsimp [fiveFormVec] at h4 ⊢
      have heq : (cu : ℝ) * (-u) + (cw : ℝ) * w = ((-cu : ℚ) : ℝ) * u + (cw : ℝ) * w := by
        push_cast; ring
      rwa [heq]
  · exact Or.inr ⟨a, b, hab, isSignedCoordPerm_trans (fiveFormSubtorus_neg_u α β cu cw) hperm⟩

lemma fiveFormDichotomy_of_neg_w {α β cu cw : ℚ} (h : FiveFormDichotomy α β cu (-cw)) :
    FiveFormDichotomy α β cu cw := by
  rcases h with ⟨u, w, huw⟩ | ⟨a, b, hab, hperm⟩
  · left
    refine ⟨u, -w, fun i ↦ ?_⟩
    fin_cases i
    · have h1 := huw 1
      dsimp [fiveFormVec] at h1 ⊢
      have heq : (-w - u) / 2 = -((w + u) / 2) := by ring
      rwa [heq, distInt_neg]
    · have h0 := huw 0
      dsimp [fiveFormVec] at h0 ⊢
      have heq : (-w + u) / 2 = -((w - u) / 2) := by ring
      rwa [heq, distInt_neg]
    · exact huw 2
    · have h3 := huw 3
      dsimp [fiveFormVec] at h3 ⊢
      have heq : (β : ℝ) * (-w) = -((β : ℝ) * w) := by ring
      rwa [heq, distInt_neg]
    · have h4 := huw 4
      dsimp [fiveFormVec] at h4 ⊢
      have heq : (cu : ℝ) * u + (cw : ℝ) * (-w) = (cu : ℝ) * u + ((-cw : ℚ) : ℝ) * w := by
        push_cast; ring
      rwa [heq]
  · exact Or.inr ⟨a, b, hab, isSignedCoordPerm_trans (fiveFormSubtorus_neg_w α β cu cw) hperm⟩

lemma fiveFormDichotomy_of_swap {α β cu cw : ℚ} (h : FiveFormDichotomy β α cw cu) :
    FiveFormDichotomy α β cu cw := by
  rcases h with ⟨u, w, huw⟩ | ⟨a, b, hab, hperm⟩
  · left
    refine ⟨w, u, fun i ↦ ?_⟩
    fin_cases i
    · have h0 := huw 0
      dsimp [fiveFormVec] at h0 ⊢
      have heq : (u - w) / 2 = -((w - u) / 2) := by ring
      rwa [heq, distInt_neg]
    · have h1 := huw 1
      dsimp [fiveFormVec] at h1 ⊢
      have heq : (u + w) / 2 = (w + u) / 2 := by ring
      rwa [heq]
    · exact huw 3
    · exact huw 2
    · have h4 := huw 4
      dsimp [fiveFormVec] at h4 ⊢
      have heq : (cu : ℝ) * w + (cw : ℝ) * u = (cw : ℝ) * u + (cu : ℝ) * w := by ring
      rwa [heq]
  · exact Or.inr ⟨a, b, hab, isSignedCoordPerm_trans (fiveFormSubtorus_swap α β cu cw) hperm⟩

/-- Exceptional Family F1 (`α = 1, β = 1, cu = 2p, cw = 2q, p + q = 2a`, `(p, q) ≠ (0, 0)`):
`u = X, w = X + 2Y` identifies `fiveFormSubtorus` with `b2ExtSubtorus a q`. -/
lemma fiveForm_b2Ext_F1 {p q a : ℤ} (hpq : p ≠ 0 ∨ q ≠ 0) (heven : p + q = 2 * a) :
    ∃ a' b' : ℤ, (a' ≠ 0 ∨ b' ≠ 0) ∧
      IsSignedCoordPerm (fiveFormSubtorus 1 1 (2 * p) (2 * q)) (b2ExtSubtorus a' b') := by
  have haq : a ≠ 0 ∨ q ≠ 0 := by omega
  let σ₁ : Fin 5 ≃ Fin 5 := (Equiv.swap 0 2).trans (Equiv.swap 0 1)
  refine ⟨a, q, haq, σ₁, fun _ ↦ 1, fun _ ↦ Or.inl rfl, ?_⟩
  ext x
  simp only [Set.mem_ofPred, fiveFormSubtorus, b2ExtSubtorus, subtorusFromGenerators]
  constructor
  · rintro ⟨u, w, z, hxz⟩
    refine ⟨![u, (w - u) / 2], fun i ↦ z (σ₁ i), fun i ↦ ?_⟩
    dsimp [signedPermVec]
    rw [Int.cast_one, one_mul, hxz (σ₁ i), Fin.sum_univ_two]
    have hp : (p : ℝ) = 2 * (a : ℝ) - (q : ℝ) := by
      have : (p : ℝ) + (q : ℝ) = 2 * (a : ℝ) := by exact_mod_cast heven
      linarith
    fin_cases i <;>
      (simp [σ₁, Equiv.swap_apply_def, hp, fiveFormVec, b2ExtGenerators]; try ring)
  · rintro ⟨αv, z, hαz⟩
    refine ⟨αv 0, αv 0 + 2 * αv 1, fun j ↦ z (σ₁.symm j), fun j ↦ ?_⟩
    have h := hαz (σ₁.symm j)
    dsimp [signedPermVec] at h
    rw [Int.cast_one, one_mul, σ₁.apply_symm_apply, Fin.sum_univ_two] at h
    have hp : (p : ℝ) = 2 * (a : ℝ) - (q : ℝ) := by
      have : (p : ℝ) + (q : ℝ) = 2 * (a : ℝ) := by exact_mod_cast heven
      linarith
    fin_cases j <;>
      (simp [σ₁, Equiv.swap_apply_def, hp, fiveFormVec, b2ExtGenerators] at h ⊢; linarith)

/-- Exceptional Family F2 (`α = 1/2, β = 1/2, cu = 2p, cw = 2q`, `(p, q) ≠ (0, 0)`):
`u = 2Y, w = 2X + 2Y` identifies `fiveFormSubtorus` with `b2ExtSubtorus q (p + q)`. -/
lemma fiveForm_b2Ext_F2 {p q : ℤ} (hpq : p ≠ 0 ∨ q ≠ 0) :
    ∃ a' b' : ℤ, (a' ≠ 0 ∨ b' ≠ 0) ∧
      IsSignedCoordPerm (fiveFormSubtorus (1 / 2) (1 / 2) (2 * p) (2 * q)) (b2ExtSubtorus a' b') := by
  have hqp : q ≠ 0 ∨ p + q ≠ 0 := by omega
  let σ₂ : Fin 5 ≃ Fin 5 := (Equiv.swap 2 3).trans (Equiv.swap 1 2)
  refine ⟨q, p + q, hqp, σ₂, fun _ ↦ 1, fun _ ↦ Or.inl rfl, ?_⟩
  ext x
  simp only [Set.mem_ofPred, fiveFormSubtorus, b2ExtSubtorus, subtorusFromGenerators]
  constructor
  · rintro ⟨u, w, z, hxz⟩
    refine ⟨![(w - u) / 2, u / 2], fun i ↦ z (σ₂ i), fun i ↦ ?_⟩
    dsimp [signedPermVec]
    rw [Int.cast_one, one_mul, hxz (σ₂ i), Fin.sum_univ_two]
    fin_cases i <;>
      (simp [σ₂, Equiv.swap_apply_def, fiveFormVec, b2ExtGenerators]; try ring)
  · rintro ⟨αv, z, hαz⟩
    refine ⟨2 * αv 1, 2 * αv 0 + 2 * αv 1, fun j ↦ z (σ₂.symm j), fun j ↦ ?_⟩
    have h := hαz (σ₂.symm j)
    dsimp [signedPermVec] at h
    rw [Int.cast_one, one_mul, σ₂.apply_symm_apply, Fin.sum_univ_two] at h
    fin_cases j <;>
      (simp [σ₂, Equiv.swap_apply_def, fiveFormVec, b2ExtGenerators] at h ⊢; nlinarith)

/-- Exceptional Family F3a (`α = 4m, β = 1, cu = 1, cw = 0`, `m ≥ 1`):
`u = X, w = X + 2Y` gives `(Y, X + Y, 4m X, X + 2Y, X)`, equivalent to `b2ExtSubtorus m 0`. -/
lemma fiveForm_b2Ext_F3a {m : ℤ} (hm : 1 ≤ m) :
    ∃ a' b' : ℤ, (a' ≠ 0 ∨ b' ≠ 0) ∧
      IsSignedCoordPerm (fiveFormSubtorus (4 * m) 1 1 0) (b2ExtSubtorus a' b') := by
  have hm0 : m ≠ 0 ∨ (0 : ℤ) ≠ 0 := Or.inl (by omega)
  let σ₃ : Fin 5 ≃ Fin 5 := ((Equiv.swap 0 2).trans (Equiv.swap 0 1)).trans (Equiv.swap 2 4)
  refine ⟨m, 0, hm0, σ₃, fun _ ↦ 1, fun _ ↦ Or.inl rfl, ?_⟩
  ext x
  simp only [Set.mem_ofPred, fiveFormSubtorus, b2ExtSubtorus, subtorusFromGenerators]
  constructor
  · rintro ⟨u, w, z, hxz⟩
    refine ⟨![u, (w - u) / 2], fun i ↦ z (σ₃ i), fun i ↦ ?_⟩
    dsimp [signedPermVec]
    rw [Int.cast_one, one_mul, hxz (σ₃ i), Fin.sum_univ_two]
    fin_cases i <;>
      (simp [σ₃, Equiv.swap_apply_def, fiveFormVec, b2ExtGenerators]; try ring)
  · rintro ⟨αv, z, hαz⟩
    refine ⟨αv 0, αv 0 + 2 * αv 1, fun j ↦ z (σ₃.symm j), fun j ↦ ?_⟩
    have h := hαz (σ₃.symm j)
    dsimp [signedPermVec] at h
    rw [Int.cast_one, one_mul, σ₃.apply_symm_apply, Fin.sum_univ_two] at h
    fin_cases j <;>
      (simp [σ₃, Equiv.swap_apply_def, fiveFormVec, b2ExtGenerators] at h ⊢; nlinarith)

/-- Exceptional Family F3b (`α = 1, β = 4m, cu = 3/2, cw = 1/2`, `m ≥ 1`):
`u = X + Y, w = Y - X` gives `(-X, Y, X + Y, 4(-m X + m Y), X + 2Y)`, equivalent to
`b2ExtSubtorus (-m) m`. -/
lemma fiveForm_b2Ext_F3b {m : ℤ} (hm : 1 ≤ m) :
    ∃ a' b' : ℤ, (a' ≠ 0 ∨ b' ≠ 0) ∧
      IsSignedCoordPerm (fiveFormSubtorus 1 (4 * m) (3 / 2) (1 / 2)) (b2ExtSubtorus a' b') := by
  have hmm : -m ≠ 0 ∨ m ≠ 0 := Or.inr (by omega)
  let σ₄ : Fin 5 ≃ Fin 5 := Equiv.swap 3 4
  let ε₄ : Fin 5 → ℤ := ![-1, 1, 1, 1, 1]
  have hε₄ : ∀ i : Fin 5, ε₄ i = 1 ∨ ε₄ i = -1 := by
    intro i; fin_cases i <;> decide
  refine ⟨-m, m, hmm, σ₄, ε₄, hε₄, ?_⟩
  ext x
  simp only [Set.mem_ofPred, fiveFormSubtorus, b2ExtSubtorus, subtorusFromGenerators]
  constructor
  · rintro ⟨u, w, z, hxz⟩
    refine ⟨![(u - w) / 2, (w + u) / 2], fun i ↦ ε₄ i * z (σ₄ i), fun i ↦ ?_⟩
    dsimp [signedPermVec]
    rw [hxz (σ₄ i), Fin.sum_univ_two]
    fin_cases i <;>
      (simp [σ₄, ε₄, Equiv.swap_apply_def, fiveFormVec, b2ExtGenerators]; try ring)
  · rintro ⟨αv, z, hαz⟩
    refine ⟨αv 0 + αv 1, αv 1 - αv 0, fun j ↦ ε₄ (σ₄.symm j) * z (σ₄.symm j), fun j ↦ ?_⟩
    have h := hαz (σ₄.symm j)
    dsimp [signedPermVec] at h
    rw [σ₄.apply_symm_apply, Fin.sum_univ_two] at h
    fin_cases j <;>
      (simp [σ₄, ε₄, Equiv.swap_apply_def, fiveFormVec, b2ExtGenerators] at h ⊢; nlinarith)

/-- Exceptional Family F4 (`α = 2m, β = 1/2, cu = 1/2, cw = 0`, `m ≥ 1`):
`u = 2Y, w = 2X + 2Y` gives `(X, X + 2Y, 4m Y, X + Y, Y)`, equivalent to `b2ExtSubtorus 0 m`. -/
lemma fiveForm_b2Ext_F4 {m : ℤ} (hm : 1 ≤ m) :
    ∃ a' b' : ℤ, (a' ≠ 0 ∨ b' ≠ 0) ∧
      IsSignedCoordPerm (fiveFormSubtorus (2 * m) (1 / 2) (1 / 2) 0) (b2ExtSubtorus a' b') := by
  have h0m : (0 : ℤ) ≠ 0 ∨ m ≠ 0 := Or.inr (by omega)
  let σ₅ : Fin 5 ≃ Fin 5 := ((Equiv.swap 2 3).trans (Equiv.swap 1 2)).trans (Equiv.swap 2 4)
  refine ⟨0, m, h0m, σ₅, fun _ ↦ 1, fun _ ↦ Or.inl rfl, ?_⟩
  ext x
  simp only [Set.mem_ofPred, fiveFormSubtorus, b2ExtSubtorus, subtorusFromGenerators]
  constructor
  · rintro ⟨u, w, z, hxz⟩
    refine ⟨![(w - u) / 2, u / 2], fun i ↦ z (σ₅ i), fun i ↦ ?_⟩
    dsimp [signedPermVec]
    rw [Int.cast_one, one_mul, hxz (σ₅ i), Fin.sum_univ_two]
    fin_cases i <;>
      (simp [σ₅, Equiv.swap_apply_def, fiveFormVec, b2ExtGenerators]; try ring)
  · rintro ⟨αv, z, hαz⟩
    refine ⟨2 * αv 1, 2 * αv 0 + 2 * αv 1, fun j ↦ z (σ₅.symm j), fun j ↦ ?_⟩
    have h := hαz (σ₅.symm j)
    dsimp [signedPermVec] at h
    rw [Int.cast_one, one_mul, σ₅.apply_symm_apply, Fin.sum_univ_two] at h
    fin_cases j <;>
      (simp [σ₅, Equiv.swap_apply_def, fiveFormVec, b2ExtGenerators] at h ⊢; nlinarith)

/-- Membership in the odd-parity diamond `|u - k₁| + |w - k₂| ≤ 1 / 2` (`(k₁ + k₂) % 2 = 1`)
guarantees `1 / 4 ≤ distInt ((w - u) / 2)` and `1 / 4 ≤ distInt ((w + u) / 2)`. -/
lemma distInt_diamond_coords {u w : ℝ} {k₁ k₂ : ℤ} (hodd : (k₁ + k₂) % 2 = 1)
    (hdiam : |u - (k₁ : ℝ)| + |w - (k₂ : ℝ)| ≤ 1 / 2) :
    1 / 4 ≤ distInt ((w - u) / 2) ∧ 1 / 4 ≤ distInt ((w + u) / 2) := by
  have h1 : |(u - (k₁ : ℝ)) - (w - (k₂ : ℝ))| ≤ 1 / 2 := by
    calc
      |(u - (k₁ : ℝ)) - (w - (k₂ : ℝ))|
        ≤ |u - (k₁ : ℝ)| + |-(w - (k₂ : ℝ))| := by
          simpa [sub_eq_add_neg] using abs_add_le (u - (k₁ : ℝ)) (-(w - (k₂ : ℝ)))
      _ = |u - (k₁ : ℝ)| + |w - (k₂ : ℝ)| := by rw [abs_neg]
      _ ≤ 1 / 2 := hdiam
  have h2 : |(u - (k₁ : ℝ)) + (w - (k₂ : ℝ))| ≤ 1 / 2 :=
    le_trans (abs_add_le _ _) hdiam
  obtain ⟨m_diff, hm_diff⟩ : ∃ m : ℤ, k₂ - k₁ = 2 * m + 1 :=
    ⟨(k₂ - k₁) / 2, by omega⟩
  obtain ⟨m_sum, hm_sum⟩ : ∃ m : ℤ, k₁ + k₂ = 2 * m + 1 :=
    ⟨(k₁ + k₂) / 2, by omega⟩
  have hdiff_R : ((k₂ : ℝ) - (k₁ : ℝ)) / 2 = (m_diff : ℝ) + 1 / 2 := by
    have : (k₂ : ℝ) - (k₁ : ℝ) = 2 * (m_diff : ℝ) + 1 := by exact_mod_cast hm_diff
    linarith
  have hsum_R : ((k₁ : ℝ) + (k₂ : ℝ)) / 2 = (m_sum : ℝ) + 1 / 2 := by
    have : (k₁ : ℝ) + (k₂ : ℝ) = 2 * (m_sum : ℝ) + 1 := by exact_mod_cast hm_sum
    linarith
  constructor
  · have hdecomp : (w - u) / 2 = (1 / 2 + ((w - (k₂ : ℝ)) - (u - (k₁ : ℝ))) / 2) + (m_diff : ℝ) := by
      linarith
    rw [hdecomp, distInt_add_int]
    rw [abs_le] at h1
    exact quarter_le_distInt_of_mem_Icc (by linarith) (by linarith)
  · have hdecomp : (w + u) / 2 = (1 / 2 + ((u - (k₁ : ℝ)) + (w - (k₂ : ℝ))) / 2) + (m_sum : ℝ) := by
      linarith
    rw [hdecomp, distInt_add_int]
    rw [abs_le] at h2
    exact quarter_le_distInt_of_mem_Icc (by linarith) (by linarith)

/-- **Convex Diamond-Box Segment Lemma**:
if `p = (u₁, w₁)` and `q = (u₂, w₂)` both lie in the convex diamond-box
`|u - k₁| + |w - k₂| ≤ 1 / 2` (`(k₁ + k₂) % 2 = 1`),
`nu + 1 / 4 ≤ α * u ≤ nu + 3 / 4`, `nw + 1 / 4 ≤ β * w ≤ nw + 3 / 4`,
and `1 / 2 ≤ |(cu * u₂ + cw * w₂) - (cu * u₁ + cw * w₁)|`,
then some point `(u, w)` on the segment `[p, q]` satisfies
`∀ i : Fin 5, 1 / 4 ≤ distInt (fiveFormVec α β cu cw u w i)`. -/
lemma exists_witness_of_diamond_segment {α β cu cw : ℚ}
    {k₁ k₂ nu nw : ℤ} (hodd : (k₁ + k₂) % 2 = 1)
    {u₁ w₁ u₂ w₂ : ℝ}
    (hd₁ : |u₁ - (k₁ : ℝ)| + |w₁ - (k₂ : ℝ)| ≤ 1 / 2)
    (hd₂ : |u₂ - (k₁ : ℝ)| + |w₂ - (k₂ : ℝ)| ≤ 1 / 2)
    (hu₁_lo : (nu : ℝ) + 1 / 4 ≤ (α : ℝ) * u₁) (hu₁_hi : (α : ℝ) * u₁ ≤ (nu : ℝ) + 3 / 4)
    (hu₂_lo : (nu : ℝ) + 1 / 4 ≤ (α : ℝ) * u₂) (hu₂_hi : (α : ℝ) * u₂ ≤ (nu : ℝ) + 3 / 4)
    (hw₁_lo : (nw : ℝ) + 1 / 4 ≤ (β : ℝ) * w₁) (hw₁_hi : (β : ℝ) * w₁ ≤ (nw : ℝ) + 3 / 4)
    (hw₂_lo : (nw : ℝ) + 1 / 4 ≤ (β : ℝ) * w₂) (hw₂_hi : (β : ℝ) * w₂ ≤ (nw : ℝ) + 3 / 4)
    (hspan : 1 / 2 ≤ |((cu : ℝ) * u₂ + (cw : ℝ) * w₂) - ((cu : ℝ) * u₁ + (cw : ℝ) * w₁)|) :
    ∃ u w : ℝ, ∀ i : Fin 5, 1 / 4 ≤ distInt (fiveFormVec α β cu cw u w i) := by
  let s : ℝ := ((cu : ℝ) * u₂ + (cw : ℝ) * w₂) - ((cu : ℝ) * u₁ + (cw : ℝ) * w₁)
  let θ : ℝ := (cu : ℝ) * u₁ + (cw : ℝ) * w₁
  rcases exists_mem_Icc_distInt_ge_quarter_of_half_le (a := 0) (b := 1) (s := s)
      (by norm_num) (by simpa [s] using hspan) θ with ⟨t, ht0, ht1, ht_dist⟩
  let u : ℝ := (1 - t) * u₁ + t * u₂
  let w : ℝ := (1 - t) * w₁ + t * w₂
  have ht1_nn : 0 ≤ 1 - t := by linarith
  have hdiam_t : |u - (k₁ : ℝ)| + |w - (k₂ : ℝ)| ≤ 1 / 2 := by
    have hu_eq : u - (k₁ : ℝ) = (1 - t) * (u₁ - (k₁ : ℝ)) + t * (u₂ - (k₁ : ℝ)) := by
      dsimp [u]; ring
    have hw_eq : w - (k₂ : ℝ) = (1 - t) * (w₁ - (k₂ : ℝ)) + t * (w₂ - (k₂ : ℝ)) := by
      dsimp [w]; ring
    have hau : |u - (k₁ : ℝ)| ≤ (1 - t) * |u₁ - (k₁ : ℝ)| + t * |u₂ - (k₁ : ℝ)| := by
      rw [hu_eq]
      calc
        |(1 - t) * (u₁ - (k₁ : ℝ)) + t * (u₂ - (k₁ : ℝ))|
          ≤ |(1 - t) * (u₁ - (k₁ : ℝ))| + |t * (u₂ - (k₁ : ℝ))| := abs_add_le _ _
        _ = (1 - t) * |u₁ - (k₁ : ℝ)| + t * |u₂ - (k₁ : ℝ)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ht1_nn, abs_of_nonneg ht0]
    have haw : |w - (k₂ : ℝ)| ≤ (1 - t) * |w₁ - (k₂ : ℝ)| + t * |w₂ - (k₂ : ℝ)| := by
      rw [hw_eq]
      calc
        |(1 - t) * (w₁ - (k₂ : ℝ)) + t * (w₂ - (k₂ : ℝ))|
          ≤ |(1 - t) * (w₁ - (k₂ : ℝ))| + |t * (w₂ - (k₂ : ℝ))| := abs_add_le _ _
        _ = (1 - t) * |w₁ - (k₂ : ℝ)| + t * |w₂ - (k₂ : ℝ)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ht1_nn, abs_of_nonneg ht0]
    nlinarith
  rcases distInt_diamond_coords hodd hdiam_t with ⟨hf0, hf1⟩
  refine ⟨u, w, fun i ↦ ?_⟩
  fin_cases i
  · exact hf0
  · exact hf1
  · dsimp [fiveFormVec]
    have heq : (α : ℝ) * u = ((1 - t) * ((α : ℝ) * u₁ - (nu : ℝ)) +
        t * ((α : ℝ) * u₂ - (nu : ℝ))) + (nu : ℝ) := by dsimp [u]; ring
    rw [heq, distInt_add_int]
    exact quarter_le_distInt_of_mem_Icc (by nlinarith) (by nlinarith)
  · dsimp [fiveFormVec]
    have heq : (β : ℝ) * w = ((1 - t) * ((β : ℝ) * w₁ - (nw : ℝ)) +
        t * ((β : ℝ) * w₂ - (nw : ℝ))) + (nw : ℝ) := by dsimp [w]; ring
    rw [heq, distInt_add_int]
    exact quarter_le_distInt_of_mem_Icc (by nlinarith) (by nlinarith)
  · dsimp [fiveFormVec]
    have heq : (cu : ℝ) * u + (cw : ℝ) * w = θ + s * t := by dsimp [u, w, θ, s]; ring
    rwa [heq]

/-- Classical Three-Runner Theorem for arbitrary nonzero rational speeds `r₀, r₁, r₂ ∈ ℚ \ {0}`. -/
lemma lonely_runner_three_rat {r₀ r₁ r₂ : ℚ} (h₀ : r₀ ≠ 0) (h₁ : r₁ ≠ 0) (h₂ : r₂ ≠ 0) :
    ∃ t : ℝ, 1 / 4 ≤ distInt ((r₀ : ℝ) * t) ∧
      1 / 4 ≤ distInt ((r₁ : ℝ) * t) ∧
      1 / 4 ≤ distInt ((r₂ : ℝ) * t) := by
  let D : ℕ := r₀.den * r₁.den * r₂.den
  have hD_pos : 0 < D := Nat.mul_pos (Nat.mul_pos r₀.pos r₁.pos) r₂.pos
  let v : Fin 3 → ℤ :=
    ![r₀.num * (r₁.den : ℤ) * (r₂.den : ℤ),
      r₁.num * (r₀.den : ℤ) * (r₂.den : ℤ),
      r₂.num * (r₀.den : ℤ) * (r₁.den : ℤ)]
  have hv_nz : ∀ i : Fin 3, v i ≠ 0 := by
    intro i
    fin_cases i
    · dsimp [v]
      exact mul_ne_zero (mul_ne_zero (Rat.num_ne_zero.mpr h₀) (by exact_mod_cast (ne_of_gt r₁.pos)))
        (by exact_mod_cast (ne_of_gt r₂.pos))
    · dsimp [v]
      exact mul_ne_zero (mul_ne_zero (Rat.num_ne_zero.mpr h₁) (by exact_mod_cast (ne_of_gt r₀.pos)))
        (by exact_mod_cast (ne_of_gt r₂.pos))
    · dsimp [v]
      exact mul_ne_zero (mul_ne_zero (Rat.num_ne_zero.mpr h₂) (by exact_mod_cast (ne_of_gt r₀.pos)))
        (by exact_mod_cast (ne_of_gt r₁.pos))
  have hcard : (Finset.univ.image (fun i : Fin 3 ↦ (v i).natAbs)).card ≤ 3 :=
    le_trans Finset.card_image_le (by simp)
  rcases lonely_runner_le_three_distinct_abs v hv_nz hcard with ⟨τ, hτ⟩
  refine ⟨(D : ℝ) * τ, ?_, ?_, ?_⟩
  · have h := hτ 0
    have heq : (r₀ : ℝ) * ((D : ℝ) * τ) = τ * (v 0 : ℝ) := by
      have hr : (r₀ : ℚ) * (D : ℚ) = (v 0 : ℚ) := by
        conv_lhs => rw [← Rat.num_div_den r₀]
        dsimp [D, v]; push_cast
        have hd : (r₀.den : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt r₀.pos)
        field_simp [hd]
      have hrR : (r₀ : ℝ) * (D : ℝ) = (v 0 : ℝ) := by exact_mod_cast hr
      rw [← mul_assoc, hrR, mul_comm]
    rwa [heq]
  · have h := hτ 1
    have heq : (r₁ : ℝ) * ((D : ℝ) * τ) = τ * (v 1 : ℝ) := by
      have hr : (r₁ : ℚ) * (D : ℚ) = (v 1 : ℚ) := by
        conv_lhs => rw [← Rat.num_div_den r₁]
        dsimp [D, v]; push_cast
        have hd : (r₁.den : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt r₁.pos)
        field_simp [hd]
      have hrR : (r₁ : ℝ) * (D : ℝ) = (v 1 : ℝ) := by exact_mod_cast hr
      rw [← mul_assoc, hrR, mul_comm]
    rwa [heq]
  · have h := hτ 2
    have heq : (r₂ : ℝ) * ((D : ℝ) * τ) = τ * (v 2 : ℝ) := by
      have hr : (r₂ : ℚ) * (D : ℚ) = (v 2 : ℚ) := by
        conv_lhs => rw [← Rat.num_div_den r₂]
        dsimp [D, v]; push_cast
        have hd : (r₂.den : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt r₂.pos)
        field_simp [hd]
      have hrR : (r₂ : ℝ) * (D : ℝ) = (v 2 : ℝ) := by exact_mod_cast hr
      rw [← mul_assoc, hrR, mul_comm]
    rwa [heq]

/-! ### Section 3: The Rational Five-Form Dichotomy Theorem -/

/-- Nearest integer `⌊x + 1 / 2⌋` realizing `|x - z| = distInt x`. -/
private lemma exists_int_abs_sub_eq_distInt (x : ℝ) :
    ∃ z : ℤ, |x - (z : ℝ)| = distInt x := by
  by_cases hle : Int.fract x ≤ 1 / 2
  · refine ⟨⌊x⌋, ?_⟩
    have hf : x - (⌊x⌋ : ℝ) = Int.fract x := by linarith [Int.floor_add_fract x]
    rw [hf, abs_of_nonneg (Int.fract_nonneg x)]
    unfold distInt
    exact (min_eq_left (by linarith)).symm
  · refine ⟨⌊x⌋ + 1, ?_⟩
    have hf : x - ((⌊x⌋ + 1 : ℤ) : ℝ) = -(1 - Int.fract x) := by
      push_cast; linarith [Int.floor_add_fract x]
    rw [hf, abs_neg, abs_of_nonneg (by linarith [Int.fract_lt_one x])]
    unfold distInt
    exact (min_eq_right (by linarith)).symm

/-- **Case A (`cw = 0`, `cu > 0`)**: five-form dichotomy when `f₄(u, w) = cu * u` depends only on `u`. -/
private lemma fiveFormDichotomy_cw_zero_pos {α β cu : ℚ}
    (hα : 0 < α) (hβ : 0 < β) (hcu : 0 < cu) :
    FiveFormDichotomy α β cu 0 := by
  by_cases h2β_int : ∃ B : ℤ, (2 : ℚ) * β = (B : ℚ)
  · rcases h2β_int with ⟨B, hB_eq⟩
    have hB_pos : 1 ≤ B := by
      have : (0 : ℚ) < (B : ℚ) := by rw [← hB_eq]; positivity
      have h0 : (0 : ℤ) < B := by exact_mod_cast this
      omega
    by_cases hB_odd : B % 2 = 1
    · -- `2 * β = 2 * k + 1` odd (`β = (2k + 1) / 2`, `k ≥ 0`):
      obtain ⟨k, hk⟩ : ∃ k : ℤ, B = 2 * k + 1 := ⟨B / 2, by omega⟩
      have hk_nn : 0 ≤ k := by omega
      have hβ_val : (β : ℝ) = (k : ℝ) + 1 / 2 := by
        have hQ : (2 : ℚ) * β = (2 * k + 1 : ℚ) := by rw [hB_eq, hk]; push_cast; ring
        have hR : (2 : ℝ) * (β : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hQ
        linarith
      rcases one_shifted_three_runner_rat (r₀ := α) (r₁ := cu) (r₂ := 1 / 2)
          (ne_of_gt hα) (ne_of_gt hcu) (by norm_num) (1 / 2) with
        ⟨m, hm1, hα_eq, hcu_eq, _⟩ | ⟨m, hm1, hcu_eq, hα_eq, _⟩ | ⟨u, hu₀, hu₁, hu₂⟩
      · -- `α = 1 / 2, cu = 2 * m`:
        have hα_val : α = 1 / 2 := by
          rw [abs_of_pos hα, abs_of_pos (by norm_num : (0 : ℚ) < 1 / 2)] at hα_eq
          exact hα_eq
        have hcu_val : cu = 2 * (m : ℚ) := by
          rw [abs_of_pos hcu, abs_of_pos (by norm_num : (0 : ℚ) < 1 / 2)] at hcu_eq
          linarith
        by_cases hk0 : k = 0
        · -- `β = 1 / 2` => Exceptional Family F2 (`p = m, q = 0`)!
          right
          have hβ_half : β = 1 / 2 := by
            have : (2 : ℚ) * β = 1 := by rw [hB_eq, hk, hk0]; norm_num
            linarith
          rw [hα_val, hβ_half, hcu_val]
          simpa using fiveForm_b2Ext_F2 (p := m) (q := 0) (Or.inl (by omega))
        · -- `k ≥ 1` (`β ≥ 3 / 2`): slice `u = 1 - 1 / (4m)` in `D_{1, 0}`:
          left
          have hk1 : 1 ≤ k := by omega
          have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
          have hβR_ge : (3 / 2 : ℝ) ≤ (β : ℝ) := by
            have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
            linarith
          let u : ℝ := 1 - 1 / (4 * (m : ℝ))
          have hd_pos : (0 : ℝ) < 1 / (4 * (m : ℝ)) := by positivity
          have hd_le : 1 / (4 * (m : ℝ)) ≤ 1 / 4 := by
            rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
          let wa : ℝ := -(1 / 2 - 1 / (4 * (m : ℝ)))
          let wb : ℝ := 1 / 2 - 1 / (4 * (m : ℝ))
          have hw_len : 1 / 2 ≤ |(β : ℝ)| * (wb - wa) := by
            rw [abs_of_pos (by linarith : (0 : ℝ) < (β : ℝ))]
            have hwb_wa : wb - wa = 1 - 1 / (2 * (m : ℝ)) := by
              dsimp [wa, wb]; field_simp [show (m : ℝ) ≠ 0 by linarith]; ring
            rw [hwb_wa]
            have h12 : (1 / 2 : ℝ) ≤ 1 - 1 / (2 * (m : ℝ)) := by
              have : 1 / (2 * (m : ℝ)) ≤ 1 / 2 := by
                rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
              linarith
            nlinarith
          rcases exists_mem_Icc_distInt_ge_quarter_of_half_le (a := wa) (b := wb) (s := (β : ℝ))
              (by dsimp [wa, wb]; linarith) hw_len 0 with ⟨w, hwa, hwb, hw_dist⟩
          rw [zero_add] at hw_dist
          have hdiam : |u - ((1 : ℤ) : ℝ)| + |w - ((0 : ℤ) : ℝ)| ≤ 1 / 2 := by
            have hu_abs : |u - 1| = 1 / (4 * (m : ℝ)) := by
              have : u - 1 = -(1 / (4 * (m : ℝ))) := by dsimp [u]; ring
              rw [this, abs_neg, abs_of_pos hd_pos]
            have hw_abs : |w - 0| ≤ 1 / 2 - 1 / (4 * (m : ℝ)) := by
              rw [sub_zero, abs_le]; exact ⟨hwa, hwb⟩
            push_cast; linarith
          rcases distInt_diamond_coords (k₁ := 1) (k₂ := 0) (by decide) hdiam with ⟨hf0, hf1⟩
          refine ⟨u, w, fun i ↦ ?_⟩
          fin_cases i
          · exact hf0
          · exact hf1
          · dsimp [fiveFormVec]; rw [hα_val]; push_cast
            exact quarter_le_distInt_of_mem_Icc (by dsimp [u]; linarith) (by dsimp [u]; linarith)
          · simpa [fiveFormVec] using hw_dist
          · dsimp [fiveFormVec]; rw [hcu_val]; push_cast
            have : (2 * (m : ℝ)) * u + 0 * w = (1 / 2 : ℝ) + ((2 * m - 1 : ℤ) : ℝ) := by
              dsimp [u]; push_cast; field_simp [show (m : ℝ) ≠ 0 by linarith]; ring
            rw [this, distInt_add_int]
            exact quarter_le_distInt_of_mem_Icc (by norm_num) (by norm_num)
      · -- `cu = 1 / 2, α = 2 * m`:
        have hcu_val : cu = 1 / 2 := by
          rw [abs_of_pos hcu, abs_of_pos (by norm_num : (0 : ℚ) < 1 / 2)] at hcu_eq
          exact hcu_eq
        have hα_val : α = 2 * (m : ℚ) := by
          rw [abs_of_pos hα, abs_of_pos (by norm_num : (0 : ℚ) < 1 / 2)] at hα_eq
          linarith
        by_cases hk0 : k = 0
        · -- `β = 1 / 2` => Exceptional Family F4!
          right
          have hβ_half : β = 1 / 2 := by
            have : (2 : ℚ) * β = 1 := by rw [hB_eq, hk, hk0]; norm_num
            linarith
          rw [hα_val, hβ_half, hcu_val]
          exact fiveForm_b2Ext_F4 hm1
        · -- `k ≥ 1` (`β ≥ 3 / 2`): same slice `u = 1 - 1 / (4m)` in `D_{1, 0}`:
          left
          have hk1 : 1 ≤ k := by omega
          have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
          have hβR_ge : (3 / 2 : ℝ) ≤ (β : ℝ) := by
            have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
            linarith
          let u : ℝ := 1 - 1 / (4 * (m : ℝ))
          have hd_pos : (0 : ℝ) < 1 / (4 * (m : ℝ)) := by positivity
          have hd_le : 1 / (4 * (m : ℝ)) ≤ 1 / 4 := by
            rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
          let wa : ℝ := -(1 / 2 - 1 / (4 * (m : ℝ)))
          let wb : ℝ := 1 / 2 - 1 / (4 * (m : ℝ))
          have hw_len : 1 / 2 ≤ |(β : ℝ)| * (wb - wa) := by
            rw [abs_of_pos (by linarith : (0 : ℝ) < (β : ℝ))]
            have hwb_wa : wb - wa = 1 - 1 / (2 * (m : ℝ)) := by
              dsimp [wa, wb]; field_simp [show (m : ℝ) ≠ 0 by linarith]; ring
            rw [hwb_wa]
            have h12 : (1 / 2 : ℝ) ≤ 1 - 1 / (2 * (m : ℝ)) := by
              have : 1 / (2 * (m : ℝ)) ≤ 1 / 2 := by
                rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
              linarith
            nlinarith
          rcases exists_mem_Icc_distInt_ge_quarter_of_half_le (a := wa) (b := wb) (s := (β : ℝ))
              (by dsimp [wa, wb]; linarith) hw_len 0 with ⟨w, hwa, hwb, hw_dist⟩
          rw [zero_add] at hw_dist
          have hdiam : |u - ((1 : ℤ) : ℝ)| + |w - ((0 : ℤ) : ℝ)| ≤ 1 / 2 := by
            have hu_abs : |u - 1| = 1 / (4 * (m : ℝ)) := by
              have : u - 1 = -(1 / (4 * (m : ℝ))) := by dsimp [u]; ring
              rw [this, abs_neg, abs_of_pos hd_pos]
            have hw_abs : |w - 0| ≤ 1 / 2 - 1 / (4 * (m : ℝ)) := by
              rw [sub_zero, abs_le]; exact ⟨hwa, hwb⟩
            push_cast; linarith
          rcases distInt_diamond_coords (k₁ := 1) (k₂ := 0) (by decide) hdiam with ⟨hf0, hf1⟩
          refine ⟨u, w, fun i ↦ ?_⟩
          fin_cases i
          · exact hf0
          · exact hf1
          · dsimp [fiveFormVec]; rw [hα_val]; push_cast
            have : (2 * (m : ℝ)) * u = (1 / 2 : ℝ) + ((2 * m - 1 : ℤ) : ℝ) := by
              dsimp [u]; push_cast; field_simp [show (m : ℝ) ≠ 0 by linarith]; ring
            rw [this, distInt_add_int]
            exact quarter_le_distInt_of_mem_Icc (by norm_num) (by norm_num)
          · simpa [fiveFormVec] using hw_dist
          · dsimp [fiveFormVec]; rw [hcu_val]; push_cast
            exact quarter_le_distInt_of_mem_Icc (by dsimp [u]; linarith) (by dsimp [u]; linarith)
      · -- Generic hit at `(u, 1)`:
        left
        refine ⟨u, 1, fun i ↦ ?_⟩
        fin_cases i
        · dsimp [fiveFormVec]
          have : (1 - u) / 2 = -(((1 / 2 : ℚ) : ℝ) * u + 1 / 2) + ((1 : ℤ) : ℝ) := by
            push_cast; ring
          rw [this, distInt_add_int, distInt_neg]
          exact hu₂
        · dsimp [fiveFormVec]
          have : (1 + u) / 2 = ((1 / 2 : ℚ) : ℝ) * u + 1 / 2 := by push_cast; ring
          rwa [this]
        · exact hu₀
        · dsimp [fiveFormVec]; rw [hβ_val, mul_one]
          have : (k : ℝ) + 1 / 2 = (1 / 2 : ℝ) + (k : ℝ) := by ring
          rw [this, distInt_add_int]
          exact quarter_le_distInt_of_mem_Icc (by norm_num) (by norm_num)
        · dsimp [fiveFormVec]; simpa using hu₁
    · -- `2 * β = 2 * k` even (`β = k ≥ 1` integer):
      obtain ⟨k, hk⟩ : ∃ k : ℤ, B = 2 * k := ⟨B / 2, by omega⟩
      have hk1 : 1 ≤ k := by omega
      have hβ_val : β = (k : ℚ) := by
        have : (2 : ℚ) * β = 2 * (k : ℚ) := by rw [hB_eq, hk]; push_cast; ring
        linarith
      rcases one_shifted_three_runner_rat (r₀ := α) (r₁ := cu) (r₂ := 1)
          (ne_of_gt hα) (ne_of_gt hcu) one_ne_zero (-1 / 2) with
        ⟨m, hm1, hα_eq, hcu_eq, _⟩ | ⟨m, hm1, hcu_eq, hα_eq, _⟩ | ⟨u, hu₀, hu₁, hu₂⟩
      · -- `α = 1, cu = 4 * m`:
        have hα_val : α = 1 := by
          rw [abs_of_pos hα, abs_one] at hα_eq; exact hα_eq
        have hcu_val : cu = 4 * (m : ℚ) := by
          rw [abs_of_pos hcu, abs_one, mul_one] at hcu_eq; exact hcu_eq
        by_cases hk_eq1 : k = 1
        · -- `β = 1` => Exceptional Family F1 (`p = 2m, q = 0, a = m`)!
          right
          rw [hα_val, hβ_val, hk_eq1, hcu_val]
          have h4 : (4 : ℚ) * (m : ℚ) = 2 * ((2 * m : ℤ) : ℚ) := by push_cast; ring
          rw [h4]
          simpa using fiveForm_b2Ext_F1 (p := 2 * m) (q := 0) (a := m)
            (Or.inl (by omega)) (by omega)
        · -- `k ≥ 2` (`β ≥ 2`): slice `u = 1 / 4 + 1 / (8m)` in `D_{0, 1}`:
          left
          have hk2 : 2 ≤ k := by omega
          have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
          have hβR_ge : (2 : ℝ) ≤ (β : ℝ) := by
            rw [hβ_val]; exact_mod_cast hk2
          let u : ℝ := 1 / 4 + 1 / (8 * (m : ℝ))
          have hu_pos : 0 < u := by dsimp [u]; positivity
          have hu_le : u ≤ 3 / 8 := by
            have : 1 / (8 * (m : ℝ)) ≤ 1 / 8 := by
              rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
            dsimp [u]; linarith
          let wa : ℝ := 1 / 2 + u
          let wb : ℝ := 3 / 2 - u
          have hw_len : 1 / 2 ≤ |(β : ℝ)| * (wb - wa) := by
            rw [abs_of_pos (by linarith : (0 : ℝ) < (β : ℝ))]
            have hwb_wa : wb - wa = 1 - 2 * u := by dsimp [wa, wb]; ring
            rw [hwb_wa]; nlinarith
          rcases exists_mem_Icc_distInt_ge_quarter_of_half_le (a := wa) (b := wb) (s := (β : ℝ))
              (by dsimp [wa, wb]; linarith) hw_len 0 with ⟨w, hwa, hwb, hw_dist⟩
          rw [zero_add] at hw_dist
          have hdiam : |u - ((0 : ℤ) : ℝ)| + |w - ((1 : ℤ) : ℝ)| ≤ 1 / 2 := by
            push_cast; rw [sub_zero, abs_of_pos hu_pos]
            have : |w - 1| ≤ 1 / 2 - u := by rw [abs_le]; dsimp [wa, wb] at hwa hwb; constructor <;> linarith
            linarith
          rcases distInt_diamond_coords (k₁ := 0) (k₂ := 1) (by decide) hdiam with ⟨hf0, hf1⟩
          refine ⟨u, w, fun i ↦ ?_⟩
          fin_cases i
          · exact hf0
          · exact hf1
          · dsimp [fiveFormVec]; rw [hα_val]; push_cast; rw [one_mul]
            have hu_ge : 1 / 4 ≤ u := by
              have : (0 : ℝ) < 1 / (8 * (m : ℝ)) := by positivity
              dsimp [u]; linarith
            exact quarter_le_distInt_of_mem_Icc hu_ge (by linarith)
          · simpa [fiveFormVec] using hw_dist
          · dsimp [fiveFormVec]; rw [hcu_val]; push_cast
            have : (4 * (m : ℝ)) * u + 0 * w = (1 / 2 : ℝ) + (m : ℝ) := by
              dsimp [u]; field_simp [show (m : ℝ) ≠ 0 by linarith]; ring
            rw [this, distInt_add_int]
            exact quarter_le_distInt_of_mem_Icc (by norm_num) (by norm_num)
      · -- `cu = 1, α = 4 * m`:
        have hcu_val : cu = 1 := by
          rw [abs_of_pos hcu, abs_one] at hcu_eq; exact hcu_eq
        have hα_val : α = 4 * (m : ℚ) := by
          rw [abs_of_pos hα, abs_one, mul_one] at hα_eq; exact hα_eq
        by_cases hk_eq1 : k = 1
        · -- `β = 1` => Exceptional Family F3a!
          right
          rw [hα_val, hβ_val, hk_eq1, hcu_val]
          simpa using fiveForm_b2Ext_F3a hm1
        · -- `k ≥ 2`: same slice `u = 1 / 4 + 1 / (8m)` in `D_{0, 1}`:
          left
          have hk2 : 2 ≤ k := by omega
          have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
          have hβR_ge : (2 : ℝ) ≤ (β : ℝ) := by
            rw [hβ_val]; exact_mod_cast hk2
          let u : ℝ := 1 / 4 + 1 / (8 * (m : ℝ))
          have hu_pos : 0 < u := by dsimp [u]; positivity
          have hu_le : u ≤ 3 / 8 := by
            have : 1 / (8 * (m : ℝ)) ≤ 1 / 8 := by
              rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
            dsimp [u]; linarith
          let wa : ℝ := 1 / 2 + u
          let wb : ℝ := 3 / 2 - u
          have hw_len : 1 / 2 ≤ |(β : ℝ)| * (wb - wa) := by
            rw [abs_of_pos (by linarith : (0 : ℝ) < (β : ℝ))]
            have hwb_wa : wb - wa = 1 - 2 * u := by dsimp [wa, wb]; ring
            rw [hwb_wa]; nlinarith
          rcases exists_mem_Icc_distInt_ge_quarter_of_half_le (a := wa) (b := wb) (s := (β : ℝ))
              (by dsimp [wa, wb]; linarith) hw_len 0 with ⟨w, hwa, hwb, hw_dist⟩
          rw [zero_add] at hw_dist
          have hdiam : |u - ((0 : ℤ) : ℝ)| + |w - ((1 : ℤ) : ℝ)| ≤ 1 / 2 := by
            push_cast; rw [sub_zero, abs_of_pos hu_pos]
            have : |w - 1| ≤ 1 / 2 - u := by rw [abs_le]; dsimp [wa, wb] at hwa hwb; constructor <;> linarith
            linarith
          rcases distInt_diamond_coords (k₁ := 0) (k₂ := 1) (by decide) hdiam with ⟨hf0, hf1⟩
          refine ⟨u, w, fun i ↦ ?_⟩
          fin_cases i
          · exact hf0
          · exact hf1
          · dsimp [fiveFormVec]; rw [hα_val]; push_cast
            have : (4 * (m : ℝ)) * u = (1 / 2 : ℝ) + (m : ℝ) := by
              dsimp [u]; field_simp [show (m : ℝ) ≠ 0 by linarith]; ring
            rw [this, distInt_add_int]
            exact quarter_le_distInt_of_mem_Icc (by norm_num) (by norm_num)
          · simpa [fiveFormVec] using hw_dist
          · dsimp [fiveFormVec]; rw [hcu_val]; push_cast
            have : 1 * u + 0 * w = u := by ring
            rw [this]
            have hu_ge : 1 / 4 ≤ u := by
              have : (0 : ℝ) < 1 / (8 * (m : ℝ)) := by positivity
              dsimp [u]; linarith
            exact quarter_le_distInt_of_mem_Icc hu_ge (by linarith)
      · -- Generic hit `u` with `1 / 4 ≤ distInt (u - 1 / 2)`:
        left
        have hdu : distInt u ≤ 1 / 4 := by
          have h := distInt_sub_half u
          have hu₂' : 1 / 4 ≤ distInt (u - 1 / 2) := by
            have : ((1 : ℚ) : ℝ) * u + (-1 / 2) = u - 1 / 2 := by push_cast; ring
            rwa [← this]
          linarith
        rcases exists_int_abs_sub_eq_distInt u with ⟨k₁, hk₁⟩
        let k₂ : ℤ := k₁ + 1
        let wa : ℝ := (k₂ : ℝ) - (1 / 2 - distInt u)
        let wb : ℝ := (k₂ : ℝ) + (1 / 2 - distInt u)
        have hβR_ge : (1 : ℝ) ≤ (β : ℝ) := by rw [hβ_val]; exact_mod_cast hk1
        have hw_len : 1 / 2 ≤ |(β : ℝ)| * (wb - wa) := by
          rw [abs_of_pos (by linarith : (0 : ℝ) < (β : ℝ))]
          have : wb - wa = 1 - 2 * distInt u := by dsimp [wa, wb]; ring
          rw [this]; nlinarith
        rcases exists_mem_Icc_distInt_ge_quarter_of_half_le (a := wa) (b := wb) (s := (β : ℝ))
            (by dsimp [wa, wb]; linarith) hw_len 0 with ⟨w, hwa, hwb, hw_dist⟩
        rw [zero_add] at hw_dist
        have hdiam : |u - (k₁ : ℝ)| + |w - (k₂ : ℝ)| ≤ 1 / 2 := by
          rw [hk₁]
          have : |w - (k₂ : ℝ)| ≤ 1 / 2 - distInt u := by
            rw [abs_le]; dsimp [wa, wb] at hwa hwb; constructor <;> linarith
          linarith
        have hodd : (k₁ + k₂) % 2 = 1 := by dsimp [k₂]; omega
        rcases distInt_diamond_coords hodd hdiam with ⟨hf0, hf1⟩
        refine ⟨u, w, fun i ↦ ?_⟩
        fin_cases i
        · exact hf0
        · exact hf1
        · exact hu₀
        · simpa [fiveFormVec] using hw_dist
        · dsimp [fiveFormVec]; simpa using hu₁
  · -- `2 * β ∉ ℤ`: choose `m ∈ ℤ` with `distInt (m * (2 * β)) ≥ 1 / 4`, set `w = 2 * m`:
    left
    have h2β_not_int : ∀ z : ℤ, (2 : ℝ) * (β : ℝ) ≠ (z : ℝ) := by
      intro z hz
      apply h2β_int
      refine ⟨z, ?_⟩
      exact_mod_cast hz
    rcases exists_int_mul_distInt_ge_quarter h2β_not_int with ⟨m, hm_dist⟩
    rcases lonely_runner_three_rat (r₀ := 1 / 2) (r₁ := α) (r₂ := cu)
        (by norm_num) (ne_of_gt hα) (ne_of_gt hcu) with ⟨u, hu₀, hu₁, hu₂⟩
    refine ⟨u, 2 * (m : ℝ), fun i ↦ ?_⟩
    fin_cases i
    · dsimp [fiveFormVec]
      have : (2 * (m : ℝ) - u) / 2 = -(((1 / 2 : ℚ) : ℝ) * u) + (m : ℝ) := by push_cast; ring
      rw [this, distInt_add_int, distInt_neg]
      exact hu₀
    · dsimp [fiveFormVec]
      have : (2 * (m : ℝ) + u) / 2 = ((1 / 2 : ℚ) : ℝ) * u + (m : ℝ) := by push_cast; ring
      rw [this, distInt_add_int]
      exact hu₀
    · exact hu₁
    · dsimp [fiveFormVec]
      have : (β : ℝ) * (2 * (m : ℝ)) = (m : ℝ) * (2 * (β : ℝ)) := by ring
      rwa [this]
    · dsimp [fiveFormVec]; simpa using hu₂

/-- **Case A (Full `cw = 0` or `cu = 0`)**: five-form dichotomy whenever one of `cu, cw` vanishes. -/
lemma fiveFormDichotomy_of_zero_coeff {α β cu cw : ℚ}
    (hα : 0 < α) (hβ : 0 < β) (hnz : cu ≠ 0 ∨ cw ≠ 0) (hzero : cu = 0 ∨ cw = 0) :
    FiveFormDichotomy α β cu cw := by
  rcases hzero with rfl | rfl
  · have hcw_nz : cw ≠ 0 := hnz.resolve_left (by simp)
    apply fiveFormDichotomy_of_swap
    rcases lt_or_gt_of_ne hcw_nz with hlt | hgt
    · apply fiveFormDichotomy_of_neg_u
      exact fiveFormDichotomy_cw_zero_pos hβ hα (neg_pos.mpr hlt)
    · exact fiveFormDichotomy_cw_zero_pos hβ hα hgt
  · have hcu_nz : cu ≠ 0 := hnz.resolve_right (by simp)
    rcases lt_or_gt_of_ne hcu_nz with hlt | hgt
    · apply fiveFormDichotomy_of_neg_u
      exact fiveFormDichotomy_cw_zero_pos hα hβ (neg_pos.mpr hlt)
    · exact fiveFormDichotomy_cw_zero_pos hα hβ hgt

/-! #### Case B: `cu ≠ 0`, `cw ≠ 0`, and `2 * α ∉ ℤ` or `2 * β ∉ ℤ` -/

/-- Doubling avoidance near `1 / 2`: for every `θ ∈ ℝ`, either `θ` or `2 θ` stays at torus distance
`≥ 1 / 16` from `1 / 2`. -/
private lemma distInt_double_avoid_half (θ : ℝ) :
    1 / 16 ≤ distInt (θ - 1 / 2) ∨ 1 / 16 ≤ distInt (2 * θ - 1 / 2) := by
  by_cases h1 : 1 / 16 ≤ distInt (θ - 1 / 2)
  · exact Or.inl h1
  · right
    replace h1 : distInt (θ - 1 / 2) < 1 / 16 := not_le.mp h1
    rcases exists_int_abs_sub_eq_distInt (θ - 1 / 2) with ⟨z, hz⟩
    have hδ : |(θ - 1 / 2) - (z : ℝ)| < 1 / 16 := by linarith
    rw [abs_lt] at hδ
    let δ : ℝ := (θ - 1 / 2) - (z : ℝ)
    have heq : 2 * θ - 1 / 2 = (1 / 2 + 2 * δ) + ((2 * z : ℤ) : ℝ) := by
      dsimp [δ]; push_cast; ring
    rw [heq, distInt_add_int]
    have hq : 1 / 4 ≤ distInt (1 / 2 + 2 * δ) :=
      quarter_le_distInt_of_mem_Icc (by dsimp [δ]; linarith) (by dsimp [δ]; linarith)
    linarith

/-- `(2, 3)`-multiple avoidance near `1 / 2`: for every `Φ ∈ ℝ`, either `2 Φ` or `3 Φ` stays at
torus distance `≥ 1 / 16` from `1 / 2`. -/
private lemma distInt_two_three_avoid_half (Φ : ℝ) :
    1 / 16 ≤ distInt (2 * Φ - 1 / 2) ∨ 1 / 16 ≤ distInt (3 * Φ - 1 / 2) := by
  by_cases h2 : 1 / 16 ≤ distInt (2 * Φ - 1 / 2)
  · exact Or.inl h2
  · right
    by_contra h3
    replace h2 : distInt (2 * Φ - 1 / 2) < 1 / 16 := not_le.mp h2
    replace h3 : distInt (3 * Φ - 1 / 2) < 1 / 16 := not_le.mp h3
    rcases exists_int_abs_sub_eq_distInt (2 * Φ - 1 / 2) with ⟨z₂, hz₂⟩
    rcases exists_int_abs_sub_eq_distInt (3 * Φ - 1 / 2) with ⟨z₃, hz₃⟩
    have hδ₂ : |(2 * Φ - 1 / 2) - (z₂ : ℝ)| < 1 / 16 := by linarith
    have hδ₃ : |(3 * Φ - 1 / 2) - (z₃ : ℝ)| < 1 / 16 := by linarith
    rw [abs_lt] at hδ₂ hδ₃
    let δ₂ : ℝ := (2 * Φ - 1 / 2) - (z₂ : ℝ)
    let δ₃ : ℝ := (3 * Φ - 1 / 2) - (z₃ : ℝ)
    have heq : 2 * Φ - 1 / 2 =
        (1 / 2 + 2 * (δ₃ - δ₂)) + ((2 * z₃ - 2 * z₂ - 1 : ℤ) : ℝ) := by
      dsimp [δ₂, δ₃]; push_cast; ring
    have hq : 1 / 4 ≤ distInt (2 * Φ - 1 / 2) := by
      rw [heq, distInt_add_int]
      exact quarter_le_distInt_of_mem_Icc
        (by dsimp [δ₂, δ₃]; linarith) (by dsimp [δ₂, δ₃]; linarith)
    linarith

/-- If `n ≥ 0` and `(n : ℝ) * distInt γ ∈ [1 / 4, 3 / 4]`, then `1 / 4 ≤ distInt ((n : ℝ) * γ)`. -/
private lemma distInt_int_mul_ge_quarter_of_mem_Icc {γ : ℝ} {n : ℤ}
    (hlo : 1 / 4 ≤ (n : ℝ) * distInt γ) (hhi : (n : ℝ) * distInt γ ≤ 3 / 4) :
    1 / 4 ≤ distInt ((n : ℝ) * γ) := by
  rcases exists_int_abs_sub_eq_distInt γ with ⟨z, hz⟩
  rcases abs_cases (γ - (z : ℝ)) with ⟨hpos, _⟩ | ⟨hneg, _⟩
  · have hγ : γ - (z : ℝ) = distInt γ := by linarith
    have heq : (n : ℝ) * γ = (n : ℝ) * distInt γ + ((n * z : ℤ) : ℝ) := by
      push_cast; linear_combination (n : ℝ) * hγ
    rw [heq, distInt_add_int]
    exact quarter_le_distInt_of_mem_Icc hlo hhi
  · have hγ : γ - (z : ℝ) = -distInt γ := by linarith
    have heq : (n : ℝ) * γ = -((n : ℝ) * distInt γ) + ((n * z : ℤ) : ℝ) := by
      push_cast; linear_combination (n : ℝ) * hγ
    rw [heq, distInt_add_int, distInt_neg]
    exact quarter_le_distInt_of_mem_Icc hlo hhi

/-- Universal real avoidance lemma for `0 < distInt γ < 1 / 4`. -/
private lemma exists_int_mul_hit_avoiding_half_lt_quarter {γ : ℝ}
    (hpos : 0 < distInt γ) (hlt : distInt γ < 1 / 4) (Φ : ℝ) :
    ∃ n : ℤ, 1 / 4 ≤ distInt ((n : ℝ) * γ) ∧ 1 / 16 ≤ distInt ((n : ℝ) * Φ - 1 / 2) := by
  let d₀ : ℝ := distInt γ
  by_cases hd8 : d₀ ≤ 1 / 8
  · -- `0 < d₀ ≤ 1 / 8`: `n₀ = ⌊1 / (4 * d₀)⌋ + 1` gives `n₀ * d₀ ∈ (1 / 4, 3 / 8]`:
    let n₀ : ℤ := ⌊1 / (4 * d₀)⌋ + 1
    have hlt_n₀ : 1 / (4 * d₀) < (n₀ : ℝ) := by
      dsimp [n₀]; push_cast; exact Int.lt_floor_add_one _
    have hle_n₀ : (n₀ : ℝ) - 1 ≤ 1 / (4 * d₀) := by
      dsimp [n₀]; push_cast; linarith [Int.floor_le (1 / (4 * d₀))]
    have hn₀_lo : 1 / 4 ≤ (n₀ : ℝ) * d₀ := by
      have : 1 / 4 < (n₀ : ℝ) * d₀ := by
        have h4 : (0 : ℝ) < 4 * d₀ := by positivity
        have := (div_lt_iff₀ h4).mp hlt_n₀
        linarith
      linarith
    have hn₀_hi : (n₀ : ℝ) * d₀ ≤ 3 / 8 := by
      have h4 : (0 : ℝ) < 4 * d₀ := by positivity
      have := (le_div_iff₀ h4).mp hle_n₀
      linarith
    have hhit1 : 1 / 4 ≤ distInt ((n₀ : ℝ) * γ) :=
      distInt_int_mul_ge_quarter_of_mem_Icc hn₀_lo (by linarith)
    have hhit2 : 1 / 4 ≤ distInt (((2 * n₀ : ℤ) : ℝ) * γ) :=
      distInt_int_mul_ge_quarter_of_mem_Icc
        (by push_cast; dsimp [d₀] at hn₀_lo; linarith)
        (by push_cast; dsimp [d₀] at hn₀_hi; linarith)
    rcases distInt_double_avoid_half ((n₀ : ℝ) * Φ) with hav1 | hav2
    · exact ⟨n₀, hhit1, hav1⟩
    · refine ⟨2 * n₀, hhit2, ?_⟩
      have : ((2 * n₀ : ℤ) : ℝ) * Φ - 1 / 2 = 2 * ((n₀ : ℝ) * Φ) - 1 / 2 := by push_cast; ring
      rwa [this]
  · by_cases hd316 : d₀ ≤ 3 / 16
    · -- `1 / 8 < d₀ ≤ 3 / 16`: both `n = 2` and `n = 4` work:
      have hhit2 : 1 / 4 ≤ distInt (((2 : ℤ) : ℝ) * γ) :=
        distInt_int_mul_ge_quarter_of_mem_Icc
          (by push_cast; dsimp [d₀] at hd8; linarith)
          (by push_cast; dsimp [d₀] at hd316; linarith)
      have hhit4 : 1 / 4 ≤ distInt (((4 : ℤ) : ℝ) * γ) :=
        distInt_int_mul_ge_quarter_of_mem_Icc
          (by push_cast; dsimp [d₀] at hd8; linarith)
          (by push_cast; dsimp [d₀] at hd316; linarith)
      rcases distInt_double_avoid_half (2 * Φ) with hav2 | hav4
      · exact ⟨2, hhit2, by push_cast; simpa using hav2⟩
      · refine ⟨4, hhit4, ?_⟩
        have : ((4 : ℤ) : ℝ) * Φ - 1 / 2 = 2 * (2 * Φ) - 1 / 2 := by push_cast; ring
        rwa [this]
    · -- `3 / 16 < d₀ < 1 / 4`: both `n = 2` and `n = 3` work:
      have hhit2 : 1 / 4 ≤ distInt (((2 : ℤ) : ℝ) * γ) :=
        distInt_int_mul_ge_quarter_of_mem_Icc
          (by push_cast; dsimp [d₀] at hd316; linarith)
          (by push_cast; linarith)
      have hhit3 : 1 / 4 ≤ distInt (((3 : ℤ) : ℝ) * γ) :=
        distInt_int_mul_ge_quarter_of_mem_Icc
          (by push_cast; dsimp [d₀] at hd316; linarith)
          (by push_cast; linarith)
      rcases distInt_two_three_avoid_half Φ with hav2 | hav3
      · exact ⟨2, hhit2, by push_cast; simpa using hav2⟩
      · exact ⟨3, hhit3, by push_cast; simpa using hav3⟩

/-- **Universal Real Avoidance Lemma**: for any `γ ∈ ℝ` with `0 < distInt γ < 1 / 2` and any
`Φ ∈ ℝ`, there exists `n ∈ ℤ` such that `1 / 4 ≤ distInt (n * γ)` and
`1 / 16 ≤ distInt (n * Φ - 1 / 2)`. -/
lemma exists_int_mul_hit_avoiding_half {γ : ℝ}
    (hpos : 0 < distInt γ) (hlt : distInt γ < 1 / 2) (Φ : ℝ) :
    ∃ n : ℤ, 1 / 4 ≤ distInt ((n : ℝ) * γ) ∧ 1 / 16 ≤ distInt ((n : ℝ) * Φ - 1 / 2) := by
  let d₀ : ℝ := distInt γ
  by_cases hq : d₀ < 1 / 4
  · exact exists_int_mul_hit_avoiding_half_lt_quarter hpos hq Φ
  · by_cases hd38 : d₀ ≤ 3 / 8
    · -- `1 / 4 ≤ d₀ ≤ 3 / 8`: both `n = 1` and `n = 2` work:
      have hhit1 : 1 / 4 ≤ distInt (((1 : ℤ) : ℝ) * γ) :=
        distInt_int_mul_ge_quarter_of_mem_Icc
          (by push_cast; dsimp [d₀] at hq; linarith)
          (by push_cast; dsimp [d₀] at hd38; linarith)
      have hhit2 : 1 / 4 ≤ distInt (((2 : ℤ) : ℝ) * γ) :=
        distInt_int_mul_ge_quarter_of_mem_Icc
          (by push_cast; dsimp [d₀] at hq; linarith)
          (by push_cast; dsimp [d₀] at hd38; linarith)
      rcases distInt_double_avoid_half Φ with hav1 | hav2
      · exact ⟨1, hhit1, by push_cast; simpa using hav1⟩
      · exact ⟨2, hhit2, by push_cast; simpa using hav2⟩
    · -- `3 / 8 < d₀ < 1 / 2`: `distInt (2 * γ) = 1 - 2 * d₀ ∈ (0, 1 / 4)`:
      have hd2_eq : distInt (2 * γ) = 1 - 2 * d₀ := by
        have hfr : Int.fract (1 - 2 * d₀) = 1 - 2 * d₀ :=
          Int.fract_eq_iff.mpr ⟨by dsimp [d₀] at *; linarith,
            by dsimp [d₀] at *; linarith, ⟨0, by push_cast; ring⟩⟩
        have hd_small : distInt (1 - 2 * d₀) = 1 - 2 * d₀ := by
          unfold distInt
          rw [hfr, min_eq_left (by dsimp [d₀] at *; linarith)]
        rcases exists_int_abs_sub_eq_distInt γ with ⟨z, hz⟩
        rcases abs_cases (γ - (z : ℝ)) with ⟨hp, _⟩ | ⟨hn, _⟩
        · have hγ : γ - (z : ℝ) = d₀ := by dsimp [d₀]; linarith
          have heq : 2 * γ = -(1 - 2 * d₀) + ((2 * z + 1 : ℤ) : ℝ) := by
            push_cast; linear_combination 2 * hγ
          rw [heq, distInt_add_int, distInt_neg, hd_small]
        · have hγ : γ - (z : ℝ) = -d₀ := by dsimp [d₀]; linarith
          have heq : 2 * γ = (1 - 2 * d₀) + ((2 * z - 1 : ℤ) : ℝ) := by
            push_cast; linear_combination 2 * hγ
          rw [heq, distInt_add_int, hd_small]
      have hd2_pos : 0 < distInt (2 * γ) := by rw [hd2_eq]; linarith
      have hd2_lt : distInt (2 * γ) < 1 / 4 := by rw [hd2_eq]; dsimp [d₀] at hd38; linarith
      rcases exists_int_mul_hit_avoiding_half_lt_quarter hd2_pos hd2_lt (2 * Φ) with
        ⟨n', hhit', hav'⟩
      refine ⟨2 * n', ?_, ?_⟩
      · have : ((2 * n' : ℤ) : ℝ) * γ = (n' : ℝ) * (2 * γ) := by push_cast; ring
        rwa [this]
      · have : ((2 * n' : ℤ) : ℝ) * Φ - 1 / 2 = (n' : ℝ) * (2 * Φ) - 1 / 2 := by push_cast; ring
        rwa [this]

/-- Even-integer slice helper: if `u = 2 * N` (`N ∈ ℤ`) achieves `1 / 4 ≤ distInt (α * u)` and
`1 / 16 ≤ distInt (cu * u - 1 / 2)`, then `one_shifted_three_runner_rat` finds `w ∈ ℝ` making all
five forms have torus distance `≥ 1 / 4`. -/
private lemma fiveForm_even_u_hit {α β cu cw : ℚ} (hβ : 0 < β) (hcw : 0 < cw)
    (N : ℤ) (hαu : 1 / 4 ≤ distInt ((α : ℝ) * (2 * (N : ℝ))))
    (havoid : 1 / 16 ≤ distInt ((cu : ℝ) * (2 * (N : ℝ)) - 1 / 2)) :
    ∃ u w : ℝ, ∀ i : Fin 5, 1 / 4 ≤ distInt (fiveFormVec α β cu cw u w i) := by
  let u : ℝ := 2 * (N : ℝ)
  rcases one_shifted_three_runner_rat (r₀ := 1 / 2) (r₁ := β) (r₂ := cw)
      (by norm_num) (ne_of_gt hβ) (ne_of_gt hcw) ((cu : ℝ) * u) with
    ⟨m, hm, _, _, hdist⟩ | ⟨m, hm, _, _, hdist⟩ | ⟨w, hw₀, hw₁, hw₂⟩
  · exfalso
    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hbound : 1 / (16 * (m : ℝ)) ≤ 1 / 16 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    dsimp [u] at hdist
    linarith
  · exfalso
    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hbound : 1 / (16 * (m : ℝ)) ≤ 1 / 16 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    dsimp [u] at hdist
    linarith
  · refine ⟨u, w, fun i ↦ ?_⟩
    fin_cases i
    · dsimp [fiveFormVec, u]
      have : (w - 2 * (N : ℝ)) / 2 = ((1 / 2 : ℚ) : ℝ) * w - (N : ℝ) := by push_cast; ring
      rw [this, distInt_sub_int]; exact hw₀
    · dsimp [fiveFormVec, u]
      have : (w + 2 * (N : ℝ)) / 2 = ((1 / 2 : ℚ) : ℝ) * w + (N : ℝ) := by push_cast; ring
      rw [this, distInt_add_int]; exact hw₀
    · dsimp [fiveFormVec, u]; exact hαu
    · exact hw₁
    · dsimp [fiveFormVec]
      have : (cu : ℝ) * u + (cw : ℝ) * w = (cw : ℝ) * w + (cu : ℝ) * u := by ring
      rwa [this]

/-- **Case B1 (`0 < distInt (2 * α) < 1 / 2`, i.e., `4 * α ∉ ℤ`)**: always achieves `≥ 1 / 4`. -/
private lemma fiveForm_caseB1_pos {α β cu cw : ℚ}
    (hβ : 0 < β) (hcw : 0 < cw)
    (hpos : 0 < distInt (2 * (α : ℝ))) (hlt : distInt (2 * (α : ℝ)) < 1 / 2) :
    ∃ u w : ℝ, ∀ i : Fin 5, 1 / 4 ≤ distInt (fiveFormVec α β cu cw u w i) := by
  rcases exists_int_mul_hit_avoiding_half hpos hlt (2 * (cu : ℝ)) with ⟨N, hhit, hav⟩
  refine fiveForm_even_u_hit hβ hcw N ?_ ?_
  · have : (α : ℝ) * (2 * (N : ℝ)) = (N : ℝ) * (2 * (α : ℝ)) := by ring
    rwa [this]
  · have : (cu : ℝ) * (2 * (N : ℝ)) - 1 / 2 = (N : ℝ) * (2 * (cu : ℝ)) - 1 / 2 := by ring
    rwa [this]

/-- **Case B2 (`distInt (2 * α) = 1 / 2`, i.e., `4 * α` odd integer)**: always achieves `≥ 1 / 4`. -/
private lemma fiveForm_caseB2_pos {α β cu cw : ℚ}
    (hα : 0 < α) (hβ : 0 < β) (hcu : 0 < cu) (hcw : 0 < cw)
    (hhalf : distInt (2 * (α : ℝ)) = 1 / 2) :
    ∃ u w : ℝ, ∀ i : Fin 5, 1 / 4 ≤ distInt (fiveFormVec α β cu cw u w i) := by
  -- Extract `ka : ℤ` such that `2 * α = ka + 1 / 2` (`4 * α = 2 * ka + 1`):
  have hfr : Int.fract (2 * (α : ℝ)) = 1 / 2 := by
    unfold distInt at hhalf
    have h1 : 1 / 2 ≤ Int.fract (2 * (α : ℝ)) :=
      hhalf ▸ min_le_left (Int.fract (2 * (α : ℝ))) (1 - Int.fract (2 * (α : ℝ)))
    have h2 : 1 / 2 ≤ 1 - Int.fract (2 * (α : ℝ)) :=
      hhalf ▸ min_le_right (Int.fract (2 * (α : ℝ))) (1 - Int.fract (2 * (α : ℝ)))
    linarith
  let ka : ℤ := ⌊2 * (α : ℝ)⌋
  have h2α_eq : 2 * (α : ℝ) = (ka : ℝ) + 1 / 2 := by
    dsimp [ka]; linarith [Int.floor_add_fract (2 * (α : ℝ))]
  have hα_odd_even : ∀ k : ℤ, 1 / 4 ≤ distInt ((α : ℝ) * (2 * ((1 + 2 * k : ℤ) : ℝ))) := by
    intro k
    have heq : (α : ℝ) * (2 * ((1 + 2 * k : ℤ) : ℝ)) =
        (1 / 2 : ℝ) + ((ka + k * (2 * ka + 1) : ℤ) : ℝ) := by
      push_cast; linear_combination ((1 : ℝ) + 2 * (k : ℝ)) * h2α_eq
    rw [heq, distInt_add_int]
    exact quarter_le_distInt_of_mem_Icc (by norm_num) (by norm_num)
  by_cases h4cu : ∃ C4 : ℤ, 4 * cu = (C4 : ℚ)
  · rcases h4cu with ⟨C4, hC4⟩
    have h4cuR : 4 * (cu : ℝ) = (C4 : ℝ) := by exact_mod_cast hC4
    by_cases hC4_even : C4 % 2 = 0
    · -- `2 * cu ∈ ℤ`: `N = 1` (`u = 2`) has `distInt (cu * 2 - 1 / 2) = 1 / 2 ≥ 1 / 16`:
      obtain ⟨C2, rfl⟩ : ∃ C2 : ℤ, C4 = 2 * C2 := ⟨C4 / 2, by omega⟩
      refine fiveForm_even_u_hit hβ hcw 1 (by simpa using hα_odd_even 0) ?_
      have heq : (cu : ℝ) * (2 * ((1 : ℤ) : ℝ)) - 1 / 2 = (-1 / 2 : ℝ) + (C2 : ℝ) := by
        push_cast at h4cuR ⊢; linarith
      rw [heq, distInt_add_int]
      have : (-1 / 2 : ℝ) = (1 / 2 : ℝ) - ((1 : ℤ) : ℝ) := by push_cast; ring
      rw [this, distInt_sub_int]
      have hq : 1 / 4 ≤ distInt (1 / 2 : ℝ) :=
        quarter_le_distInt_of_mem_Icc (by norm_num) (by norm_num)
      linarith
    · -- `4 * cu = 2 * kc + 1` is odd; apply `one_shifted_three_runner_rat` at `u = 2`:
      obtain ⟨kc, hkc⟩ : ∃ kc : ℤ, C4 = 2 * kc + 1 := ⟨C4 / 2, by omega⟩
      rcases one_shifted_three_runner_rat (r₀ := 1 / 2) (r₁ := β) (r₂ := cw)
          (by norm_num) (ne_of_gt hβ) (ne_of_gt hcw) ((cu : ℝ) * 2) with
        ⟨m, hm, hr0, hr1, _⟩ | ⟨m₂, hm₂, hr1, hr0, _⟩ | ⟨w, hw₀, hw₁, hw₂⟩
      · -- Exception 1: `cw = 1 / 2`, `β = 2 * m` (`m ≥ 1`):
        have hcw_val : cw = 1 / 2 := by
          rw [abs_of_pos (by norm_num : (0 : ℚ) < 1 / 2), abs_of_pos hcw] at hr0
          exact hr0.symm
        have hβ_val : β = 2 * (m : ℚ) := by
          rw [abs_of_pos hβ, abs_of_pos hcw, hcw_val] at hr1
          linarith
        have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        let ε : ℝ := if kc % 2 = 0 then 1 else -1
        have hε_sq : ε = 1 ∨ ε = -1 := by
          dsimp [ε]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
        have h8m : 0 < 1 / (8 * (m : ℝ)) ∧ 1 / (8 * (m : ℝ)) ≤ 1 / 8 := by
          refine ⟨by positivity, ?_⟩
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        refine ⟨1, ε / (4 * (m : ℝ)), fun i ↦ ?_⟩
        fin_cases i
        · dsimp [fiveFormVec]
          have : (ε / (4 * (m : ℝ)) - 1) / 2 =
              (1 / 2 + ε / (8 * (m : ℝ))) - ((1 : ℤ) : ℝ) := by push_cast; ring
          rw [this, distInt_sub_int]
          rcases hε_sq with h1 | hm1
          · rw [h1]; exact quarter_le_distInt_of_mem_Icc (by linarith) (by linarith)
          · rw [hm1]
            have : 1 / 2 + (-1 : ℝ) / (8 * (m : ℝ)) = 1 / 2 - 1 / (8 * (m : ℝ)) := by ring
            rw [this]; exact quarter_le_distInt_of_mem_Icc (by linarith) (by linarith)
        · dsimp [fiveFormVec]
          have : (ε / (4 * (m : ℝ)) + 1) / 2 = 1 / 2 + ε / (8 * (m : ℝ)) := by ring
          rw [this]
          rcases hε_sq with h1 | hm1
          · rw [h1]; exact quarter_le_distInt_of_mem_Icc (by linarith) (by linarith)
          · rw [hm1]
            have : 1 / 2 + (-1 : ℝ) / (8 * (m : ℝ)) = 1 / 2 - 1 / (8 * (m : ℝ)) := by ring
            rw [this]; exact quarter_le_distInt_of_mem_Icc (by linarith) (by linarith)
        · dsimp [fiveFormVec]
          exact quarter_le_distInt_div_of_emod (a := 2 * ka + 1) (q := 4) (by norm_num)
            (by omega) (by omega) |> fun h ↦ by
              have : (α : ℝ) * 1 = ((2 * ka + 1 : ℤ) : ℝ) / ((4 : ℤ) : ℝ) := by
                push_cast; linarith
              rwa [this]
        · dsimp [fiveFormVec]; rw [hβ_val]; push_cast
          have : (2 * (m : ℝ)) * (ε / (4 * (m : ℝ))) = ε * (1 / 2 : ℝ) := by
            field_simp [show (m : ℝ) ≠ 0 by linarith]; ring
          rw [this]
          rcases hε_sq with h1 | hm1
          · rw [h1, one_mul]; exact quarter_le_distInt_of_mem_Icc (by norm_num) (by norm_num)
          · rw [hm1]
            have : (-1 : ℝ) * (1 / 2) = -(1 / 2 : ℝ) := by ring
            rw [this, distInt_neg]
            exact quarter_le_distInt_of_mem_Icc (by norm_num) (by norm_num)
        · dsimp [fiveFormVec]; rw [hcw_val]; push_cast
          have hcuR : (cu : ℝ) = ((2 * kc + 1 : ℤ) : ℝ) / 4 := by
            rw [hkc] at h4cuR; push_cast at h4cuR ⊢; linarith
          rw [hcuR]
          by_cases hkc_even : kc % 2 = 0
          · obtain ⟨q, rfl⟩ : ∃ q : ℤ, kc = 2 * q := ⟨kc / 2, by omega⟩
            have hε1 : ε = 1 := by simp [ε, hkc_even]
            rw [hε1]
            have : (((2 * (2 * q) + 1 : ℤ) : ℝ) / 4) * 1 +
                (1 / 2 : ℝ) * (1 / (4 * (m : ℝ))) =
                (1 / 4 + 1 / (8 * (m : ℝ))) + (q : ℝ) := by push_cast; ring
            rw [this, distInt_add_int]
            exact quarter_le_distInt_of_mem_Icc (by linarith) (by linarith)
          · obtain ⟨q, rfl⟩ : ∃ q : ℤ, kc = 2 * q + 1 := ⟨kc / 2, by omega⟩
            have hεm1 : ε = -1 := by simp [ε]
            rw [hεm1]
            have : (((2 * (2 * q + 1) + 1 : ℤ) : ℝ) / 4) * 1 +
                (1 / 2 : ℝ) * ((-1 : ℝ) / (4 * (m : ℝ))) =
                (3 / 4 - 1 / (8 * (m : ℝ))) + (q : ℝ) := by push_cast; ring
            rw [this, distInt_add_int]
            exact quarter_le_distInt_of_mem_Icc (by linarith) (by linarith)
      · -- Exception 2: `β = cw = 1 / (8 * m₂)` (`m₂ ≥ 1`), so `2 * β = 1 / (4 * m₂)` hits Case B1
        -- after swapping `(u, w)`!
        have hm₂_pos : (0 : ℚ) < (m₂ : ℚ) := by exact_mod_cast (by omega : 0 < m₂)
        have hcw_val : cw = 1 / (8 * (m₂ : ℚ)) := by
          rw [abs_of_pos (by norm_num : (0 : ℚ) < 1 / 2), abs_of_pos hcw] at hr0
          field_simp [ne_of_gt hm₂_pos] at hr0 ⊢
          linarith
        have hβ_val : β = 1 / (8 * (m₂ : ℚ)) := by
          rw [abs_of_pos hβ, abs_of_pos hcw, hcw_val] at hr1
          exact hr1
        have hm₂R : (1 : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast hm₂
        have h2β_eq : 2 * (β : ℝ) = 1 / (4 * (m₂ : ℝ)) := by
          rw [hβ_val]; push_cast
          field_simp [show (m₂ : ℝ) ≠ 0 by linarith]; ring
        have h2β_bounds : 0 < 1 / (4 * (m₂ : ℝ)) ∧ 1 / (4 * (m₂ : ℝ)) ≤ 1 / 4 := by
          refine ⟨by positivity, ?_⟩
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        have hfr2β : Int.fract (2 * (β : ℝ)) = 1 / (4 * (m₂ : ℝ)) := by
          rw [h2β_eq]
          exact Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨0, by push_cast; ring⟩⟩
        have hd2β : distInt (2 * (β : ℝ)) = 1 / (4 * (m₂ : ℝ)) := by
          unfold distInt; rw [hfr2β, min_eq_left (by linarith)]
        rcases fiveForm_caseB1_pos (α := β) (β := α) (cu := cw) (cw := cu)
            hα hcu (by linarith) (by linarith) with ⟨w', u', hwu⟩
        refine ⟨u', w', fun i ↦ ?_⟩
        fin_cases i
        · have h0 := hwu 0
          dsimp [fiveFormVec] at h0 ⊢
          have : (w' - u') / 2 = -((u' - w') / 2) := by ring
          rwa [this, distInt_neg]
        · have h1 := hwu 1
          dsimp [fiveFormVec] at h1 ⊢
          have : (w' + u') / 2 = (u' + w') / 2 := by ring
          rwa [this]
        · exact hwu 3
        · exact hwu 2
        · have h4 := hwu 4
          dsimp [fiveFormVec] at h4 ⊢
          have : (cu : ℝ) * u' + (cw : ℝ) * w' = (cw : ℝ) * w' + (cu : ℝ) * u' := by ring
          rwa [this]
      · -- Witness `w` at `u = 2`:
        refine ⟨2, w, fun i ↦ ?_⟩
        fin_cases i
        · dsimp [fiveFormVec]
          have : (w - 2) / 2 = ((1 / 2 : ℚ) : ℝ) * w - ((1 : ℤ) : ℝ) := by push_cast; ring
          rw [this, distInt_sub_int]; exact hw₀
        · dsimp [fiveFormVec]
          have : (w + 2) / 2 = ((1 / 2 : ℚ) : ℝ) * w + ((1 : ℤ) : ℝ) := by push_cast; ring
          rw [this, distInt_add_int]; exact hw₀
        · simpa [fiveFormVec] using hα_odd_even 0
        · exact hw₁
        · dsimp [fiveFormVec]
          have : (cu : ℝ) * 2 + (cw : ℝ) * w = (cw : ℝ) * w + (cu : ℝ) * 2 := by ring
          rwa [this]
  · -- `4 * cu ∉ ℤ`: vary `u = 2 * (1 + 2 * k)` via `exists_int_add_mul_distInt_ge_quarter`:
    have h4cu_not_int : ∀ z : ℤ, 4 * (cu : ℝ) ≠ (z : ℝ) := by
      intro z hz
      apply h4cu
      refine ⟨z, ?_⟩
      exact_mod_cast hz
    rcases exists_int_add_mul_distInt_ge_quarter h4cu_not_int (2 * (cu : ℝ) - 1 / 2) with
      ⟨k, hk_dist⟩
    refine fiveForm_even_u_hit hβ hcw (1 + 2 * k) (hα_odd_even k) ?_
    have heq : (cu : ℝ) * (2 * ((1 + 2 * k : ℤ) : ℝ)) - 1 / 2 =
        (2 * (cu : ℝ) - 1 / 2) + (k : ℝ) * (4 * (cu : ℝ)) := by push_cast; ring
    rw [heq]; linarith

private lemma fiveFormDichotomy_caseB_pos_left {α β cu cw : ℚ}
    (hα : 0 < α) (hβ : 0 < β) (hcu : 0 < cu) (hcw : 0 < cw)
    (hnotA : ¬ ∃ A : ℤ, 2 * α = (A : ℚ)) :
    FiveFormDichotomy α β cu cw := by
  left
  have hd_pos : 0 < distInt (2 * (α : ℝ)) := by
    rw [distInt_pos_iff_not_int]
    rintro ⟨A, hA⟩
    apply hnotA
    refine ⟨A, ?_⟩
    exact_mod_cast hA
  rcases lt_or_eq_of_le (distInt_le_half (2 * (α : ℝ))) with hlt | heq
  · exact fiveForm_caseB1_pos hβ hcw hd_pos hlt
  · exact fiveForm_caseB2_pos hα hβ hcu hcw heq

private lemma fiveFormDichotomy_caseB_left {α β cu cw : ℚ}
    (hα : 0 < α) (hβ : 0 < β) (hcu : cu ≠ 0) (hcw : cw ≠ 0)
    (hnotA : ¬ ∃ A : ℤ, 2 * α = (A : ℚ)) :
    FiveFormDichotomy α β cu cw := by
  rcases lt_or_gt_of_ne hcu with hcu_lt | hcu_gt
  · apply fiveFormDichotomy_of_neg_u
    rcases lt_or_gt_of_ne hcw with hcw_lt | hcw_gt
    · apply fiveFormDichotomy_of_neg_w
      exact fiveFormDichotomy_caseB_pos_left hα hβ (neg_pos.mpr hcu_lt) (neg_pos.mpr hcw_lt) hnotA
    · exact fiveFormDichotomy_caseB_pos_left hα hβ (neg_pos.mpr hcu_lt) hcw_gt hnotA
  · rcases lt_or_gt_of_ne hcw with hcw_lt | hcw_gt
    · apply fiveFormDichotomy_of_neg_w
      exact fiveFormDichotomy_caseB_pos_left hα hβ hcu_gt (neg_pos.mpr hcw_lt) hnotA
    · exact fiveFormDichotomy_caseB_pos_left hα hβ hcu_gt hcw_gt hnotA

/-- **Case B (`cu ≠ 0, cw ≠ 0`, and `2 * α ∉ ℤ` or `2 * β ∉ ℤ`)**: always achieves `≥ 1 / 4`. -/
lemma fiveFormDichotomy_caseB {α β cu cw : ℚ}
    (hα : 0 < α) (hβ : 0 < β) (hcu : cu ≠ 0) (hcw : cw ≠ 0)
    (hnonhalf : (¬ ∃ A : ℤ, 2 * α = (A : ℚ)) ∨ (¬ ∃ B : ℤ, 2 * β = (B : ℚ))) :
    FiveFormDichotomy α β cu cw := by
  rcases hnonhalf with hnotA | hnotB
  · exact fiveFormDichotomy_caseB_left hα hβ hcu hcw hnotA
  · apply fiveFormDichotomy_of_swap
    exact fiveFormDichotomy_caseB_left hβ hα hcw hcu hnotB

/-! #### Case C: Half-Integer Lattice `2 * α = A ∈ ℤ_{≥ 1}`, `2 * β = B ∈ ℤ_{≥ 1}`, `cu ≠ 0`, `cw ≠ 0` -/

/-- **Subcase C0 (`2 * cu ∉ ℤ`)**: shifting `u = u₀ + 2 * k` preserves `f₀, f₁, f₂, f₃` modulo `1`
and varies `f₄` by `k * (2 * cu)` (`2 * cu ∉ ℤ`). -/
private lemma fiveForm_caseC_nonhalf_cu {A B : ℤ} {cu cw : ℚ}
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hnotCu : ¬ ∃ Cu : ℤ, 2 * cu = (Cu : ℚ)) :
    ∃ u w : ℝ, ∀ i : Fin 5, 1 / 4 ≤ distInt (fiveFormVec ((A : ℚ) / 2) ((B : ℚ) / 2) cu cw u w i) := by
  have h2cu_not_int : ∀ z : ℤ, 2 * (cu : ℝ) ≠ (z : ℝ) := by
    intro z hz; apply hnotCu; refine ⟨z, ?_⟩; exact_mod_cast hz
  have hAR : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hBR : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  -- Choose base point `(u₀, w₀)` with `1 / 4 ≤ distInt` on the first four forms for all `u₀ + 2k`:
  have hbase : ∃ u₀ w₀ : ℝ,
      1 / 4 ≤ distInt ((w₀ - u₀) / 2) ∧
      1 / 4 ≤ distInt ((w₀ + u₀) / 2) ∧
      (∀ k : ℤ, 1 / 4 ≤ distInt ((((A : ℚ) / 2 : ℚ) : ℝ) * (u₀ + 2 * (k : ℝ)))) ∧
      1 / 4 ≤ distInt ((((B : ℚ) / 2 : ℚ) : ℝ) * w₀) := by
    by_cases hB1 : B = 1
    · refine ⟨1 / (2 * (A : ℝ)), 1, ?_, ?_, ?_, ?_⟩
      · have hd : |1 / (2 * (A : ℝ)) - ((0 : ℤ) : ℝ)| + |(1 : ℝ) - ((1 : ℤ) : ℝ)| ≤ 1 / 2 := by
          push_cast; rw [sub_zero, sub_self, abs_zero, add_zero, abs_of_pos (by positivity)]
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        exact (distInt_diamond_coords (k₁ := 0) (k₂ := 1) (by decide) hd).1
      · have hd : |1 / (2 * (A : ℝ)) - ((0 : ℤ) : ℝ)| + |(1 : ℝ) - ((1 : ℤ) : ℝ)| ≤ 1 / 2 := by
          push_cast; rw [sub_zero, sub_self, abs_zero, add_zero, abs_of_pos (by positivity)]
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        exact (distInt_diamond_coords (k₁ := 0) (k₂ := 1) (by decide) hd).2
      · intro k
        have : (((A : ℚ) / 2 : ℚ) : ℝ) * (1 / (2 * (A : ℝ)) + 2 * (k : ℝ)) =
            (1 / 4 : ℝ) + ((A * k : ℤ) : ℝ) := by
          push_cast; field_simp [show (A : ℝ) ≠ 0 by linarith]; ring
        rw [this, distInt_add_int]
        exact quarter_le_distInt_of_mem_Icc (by norm_num) (by norm_num)
      · rw [hB1]; push_cast
        have : ((1 : ℝ) / 2) * 1 = 1 / 2 := by ring
        rw [this]; exact quarter_le_distInt_of_mem_Icc (by norm_num) (by norm_num)
    · by_cases hA1 : A = 1
      · refine ⟨1, 1 / (2 * (B : ℝ)), ?_, ?_, ?_, ?_⟩
        · have hd : |(1 : ℝ) - ((1 : ℤ) : ℝ)| + |1 / (2 * (B : ℝ)) - ((0 : ℤ) : ℝ)| ≤ 1 / 2 := by
            push_cast; rw [sub_self, abs_zero, zero_add, sub_zero, abs_of_pos (by positivity)]
            rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
          exact (distInt_diamond_coords (k₁ := 1) (k₂ := 0) (by decide) hd).1
        · have hd : |(1 : ℝ) - ((1 : ℤ) : ℝ)| + |1 / (2 * (B : ℝ)) - ((0 : ℤ) : ℝ)| ≤ 1 / 2 := by
            push_cast; rw [sub_self, abs_zero, zero_add, sub_zero, abs_of_pos (by positivity)]
            rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
          exact (distInt_diamond_coords (k₁ := 1) (k₂ := 0) (by decide) hd).2
        · intro k
          rw [hA1]; push_cast
          have : ((1 : ℝ) / 2) * (1 + 2 * (k : ℝ)) = (1 / 2 : ℝ) + (k : ℝ) := by ring
          rw [this, distInt_add_int]
          exact quarter_le_distInt_of_mem_Icc (by norm_num) (by norm_num)
        · push_cast
          have : ((B : ℝ) / 2) * (1 / (2 * (B : ℝ))) = 1 / 4 := by
            field_simp [show (B : ℝ) ≠ 0 by linarith]; ring
          rw [this]; exact quarter_le_distInt_of_mem_Icc (by norm_num) (by norm_num)
      · -- `A ≥ 2` and `B ≥ 2`:
        have hA2 : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast (by omega : 2 ≤ A)
        have hB2 : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (by omega : 2 ≤ B)
        have hu_le : 1 / (2 * (A : ℝ)) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        have hw_le : 1 / (2 * (B : ℝ)) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        have hd : |1 / (2 * (A : ℝ)) - ((0 : ℤ) : ℝ)| +
            |(1 - 1 / (2 * (B : ℝ))) - ((1 : ℤ) : ℝ)| ≤ 1 / 2 := by
          push_cast; rw [sub_zero, abs_of_pos (by positivity)]
          have : (1 - 1 / (2 * (B : ℝ))) - 1 = -(1 / (2 * (B : ℝ))) := by ring
          rw [this, abs_neg, abs_of_pos (by positivity)]; linarith
        rcases distInt_diamond_coords (k₁ := 0) (k₂ := 1) (by decide) hd with ⟨hf0, hf1⟩
        refine ⟨1 / (2 * (A : ℝ)), 1 - 1 / (2 * (B : ℝ)), hf0, hf1, ?_, ?_⟩
        · intro k
          have : (((A : ℚ) / 2 : ℚ) : ℝ) * (1 / (2 * (A : ℝ)) + 2 * (k : ℝ)) =
              (1 / 4 : ℝ) + ((A * k : ℤ) : ℝ) := by
            push_cast; field_simp [show (A : ℝ) ≠ 0 by linarith]; ring
          rw [this, distInt_add_int]
          exact quarter_le_distInt_of_mem_Icc (by norm_num) (by norm_num)
        · have : (((B : ℚ) / 2 : ℚ) : ℝ) * (1 - 1 / (2 * (B : ℝ))) =
              ((2 * B - 1 : ℤ) : ℝ) / ((4 : ℤ) : ℝ) := by
            push_cast; field_simp [show (B : ℝ) ≠ 0 by linarith]; ring
          rw [this]
          exact quarter_le_distInt_div_of_emod (by norm_num) (by omega) (by omega)
  rcases hbase with ⟨u₀, w₀, hf0, hf1, hf2, hf3⟩
  rcases exists_int_add_mul_distInt_ge_quarter h2cu_not_int ((cu : ℝ) * u₀ + (cw : ℝ) * w₀) with
    ⟨k, hk⟩
  refine ⟨u₀ + 2 * (k : ℝ), w₀, fun i ↦ ?_⟩
  fin_cases i
  · dsimp [fiveFormVec]
    have : (w₀ - (u₀ + 2 * (k : ℝ))) / 2 = (w₀ - u₀) / 2 - (k : ℝ) := by ring
    rwa [this, distInt_sub_int]
  · dsimp [fiveFormVec]
    have : (w₀ + (u₀ + 2 * (k : ℝ))) / 2 = (w₀ + u₀) / 2 + (k : ℝ) := by ring
    rwa [this, distInt_add_int]
  · exact hf2 k
  · exact hf3
  · dsimp [fiveFormVec]
    have : (cu : ℝ) * (u₀ + 2 * (k : ℝ)) + (cw : ℝ) * w₀ =
        ((cu : ℝ) * u₀ + (cw : ℝ) * w₀) + (k : ℝ) * (2 * (cu : ℝ)) := by ring
    rwa [this]

/-- Universal `± 1 / 4` shift identity: for every `θ₀ ∈ ℝ`, either `θ₀ - 1 / 4` or `θ₀ + 1 / 4`
has torus distance `≥ 1 / 4` from `ℤ`. -/
private lemma distInt_pm_quarter (θ₀ : ℝ) :
    1 / 4 ≤ distInt (θ₀ - 1 / 4) ∨ 1 / 4 ≤ distInt (θ₀ + 1 / 4) := by
  have h : distInt (θ₀ + 1 / 4) = 1 / 2 - distInt (θ₀ - 1 / 4) := by
    have : θ₀ + 1 / 4 = (θ₀ - 1 / 4) + 1 / 2 := by ring
    rw [this, distInt_add_half]
  by_cases hle : 1 / 4 ≤ distInt (θ₀ - 1 / 4)
  · exact Or.inl hle
  · exact Or.inr (by linarith)

/-- Vertical interval helper inside `D_{0, 1}` where `f₀, f₁, f₂, f₄` all stay `≥ 1 / 4` on
`w ∈ [wa, wb]` while `(B / 2) * (wb - wa) ≥ 1 / 2` hits `f₃ ≥ 1 / 4`. -/
private lemma fiveForm_w_interval_D01 {A B Cu Cw nf4 : ℤ} {u wa wb : ℝ}
    (hB : 1 ≤ B) (hab : wa ≤ wb)
    (hda : |u| + |wa - 1| ≤ 1 / 2) (hdb : |u| + |wb - 1| ≤ 1 / 2)
    (hf2 : 1 / 4 ≤ distInt (((A : ℝ) / 2) * u))
    (hf4_lo : (nf4 : ℝ) + 1 / 4 ≤ ((Cu : ℝ) / 2) * u + ((Cw : ℝ) / 2) * wa)
    (hf4_mono : ((Cu : ℝ) / 2) * u + ((Cw : ℝ) / 2) * wa ≤ ((Cu : ℝ) / 2) * u + ((Cw : ℝ) / 2) * wb)
    (hf4_hi : ((Cu : ℝ) / 2) * u + ((Cw : ℝ) / 2) * wb ≤ (nf4 : ℝ) + 3 / 4)
    (hspan : 1 / 2 ≤ ((B : ℝ) / 2) * (wb - wa)) :
    ∃ u' w' : ℝ, ∀ i : Fin 5,
      1 / 4 ≤ distInt (fiveFormVec ((A : ℚ) / 2) ((B : ℚ) / 2) ((Cu : ℚ) / 2) ((Cw : ℚ) / 2) u' w' i) := by
  have hBR : (0 : ℝ) < (B : ℝ) / 2 := by
    have : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    linarith
  rcases exists_mem_Icc_distInt_ge_quarter_of_half_le (a := wa) (b := wb) (s := (B : ℝ) / 2)
      hab (by rwa [abs_of_pos hBR]) 0 with ⟨w, hwa, hwb, hw_dist⟩
  rw [zero_add] at hw_dist
  have hdiam : |u - ((0 : ℤ) : ℝ)| + |w - ((1 : ℤ) : ℝ)| ≤ 1 / 2 := by
    push_cast; rw [sub_zero]
    have h1 : wa - 1 ≤ w - 1 := by linarith
    have h2 : w - 1 ≤ wb - 1 := by linarith
    have habs : |w - 1| ≤ max |wa - 1| |wb - 1| := by
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le (wa - 1), le_max_left |wa - 1| |wb - 1|],
             by linarith [le_abs_self (wb - 1), le_max_right |wa - 1| |wb - 1|]⟩
    rcases max_choice |wa - 1| |wb - 1| with hm | hm <;> linarith
  rcases distInt_diamond_coords (k₁ := 0) (k₂ := 1) (by decide) hdiam with ⟨hf0, hf1⟩
  refine ⟨u, w, fun i ↦ ?_⟩
  fin_cases i
  · exact hf0
  · exact hf1
  · dsimp [fiveFormVec]; push_cast; exact hf2
  · dsimp [fiveFormVec]; push_cast; exact hw_dist
  · dsimp [fiveFormVec]; push_cast
    have hCw_nn : 0 ≤ (Cw : ℝ) / 2 := by
      by_cases h : wa = wb
      · subst h; linarith [hf4_lo, hf4_hi] -- wait: Cw_nn not even needed if wa = wb!
      · have : 0 < wb - wa := lt_of_le_of_ne (sub_nonneg.mpr hab) (Ne.symm (sub_ne_zero.mpr (Ne.symm h)))
        nlinarith
    have hw_f4_lo : (nf4 : ℝ) + 1 / 4 ≤ ((Cu : ℝ) / 2) * u + ((Cw : ℝ) / 2) * w := by
      by_cases h : wa = wb
      · have : w = wa := by linarith
        rw [this]; exact hf4_lo
      · nlinarith
    have hw_f4_hi : ((Cu : ℝ) / 2) * u + ((Cw : ℝ) / 2) * w ≤ (nf4 : ℝ) + 3 / 4 := by
      by_cases h : wa = wb
      · have : w = wb := by linarith
        rw [this]; exact hf4_hi
      · nlinarith
    have heq : ((Cu : ℝ) / 2) * u + ((Cw : ℝ) / 2) * w =
        ((((Cu : ℝ) / 2) * u + ((Cw : ℝ) / 2) * w) - (nf4 : ℝ)) + (nf4 : ℝ) := by ring
    rw [heq, distInt_add_int]
    exact quarter_le_distInt_of_mem_Icc (by linarith) (by linarith)

/-- Universal even-pair witness `(u, w) = (ε / (2 * A), 1 - 1 / (2 * q) - ε / (2 * B))` (`ε ∈ {1, -1}`)
for `Cu = 2 * p ≤ A`, `Cw = 2 * q ≤ B` whenever `1 / (2 * A) + 1 / (2 * q) + 1 / (2 * B) ≤ 1 / 2`. -/
private lemma fiveForm_caseC_even_pair {A B p q : ℤ}
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hpA : 2 * p ≤ A) (hqB : 2 * q ≤ B)
    (hdiam_sum : 1 / (2 * (A : ℝ)) + 1 / (2 * (q : ℝ)) + 1 / (2 * (B : ℝ)) ≤ 1 / 2) :
    ∃ u w : ℝ, ∀ i : Fin 5,
      1 / 4 ≤ distInt (fiveFormVec ((A : ℚ) / 2) ((B : ℚ) / 2)
        (((2 * p : ℤ) : ℚ) / 2) (((2 * q : ℤ) : ℚ) / 2) u w i) := by
  have hAR : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hBR : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hpAR : 2 * (p : ℝ) ≤ (A : ℝ) := by exact_mod_cast hpA
  have hqBR : 2 * (q : ℝ) ≤ (B : ℝ) := by exact_mod_cast hqB
  let θ₀ : ℝ := (B : ℝ) / 2 - (B : ℝ) / (4 * (q : ℝ))
  have hfor_eps : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → 1 / 4 ≤ distInt (θ₀ - ε / 4) →
      ∀ i : Fin 5, 1 / 4 ≤ distInt (fiveFormVec ((A : ℚ) / 2) ((B : ℚ) / 2)
        (((2 * p : ℤ) : ℚ) / 2) (((2 * q : ℤ) : ℚ) / 2)
        (ε / (2 * (A : ℝ))) (1 - 1 / (2 * (q : ℝ)) - ε / (2 * (B : ℝ))) i) := by
    intro ε hε hθ i
    have hε_abs : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hB_gt_q : 1 / (2 * (B : ℝ)) ≤ 1 / (2 * (q : ℝ)) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    have hdiam : |ε / (2 * (A : ℝ)) - ((0 : ℤ) : ℝ)| +
        |(1 - 1 / (2 * (q : ℝ)) - ε / (2 * (B : ℝ))) - ((1 : ℤ) : ℝ)| ≤ 1 / 2 := by
      push_cast; rw [sub_zero, abs_div, hε_abs, abs_of_pos (by linarith : (0 : ℝ) < 2 * (A : ℝ))]
      rcases hε with rfl | rfl
      · have : (1 - 1 / (2 * (q : ℝ)) - 1 / (2 * (B : ℝ))) - 1 =
            -(1 / (2 * (q : ℝ)) + 1 / (2 * (B : ℝ))) := by ring
        rw [this, abs_neg, abs_of_pos (by positivity)]; linarith
      · have : (1 - 1 / (2 * (q : ℝ)) - (-1 : ℝ) / (2 * (B : ℝ))) - 1 =
            -(1 / (2 * (q : ℝ)) - 1 / (2 * (B : ℝ))) := by ring
        rw [this, abs_neg, abs_of_nonneg (by linarith)]
        have : (0 : ℝ) < 1 / (2 * (B : ℝ)) := by positivity
        linarith
    rcases distInt_diamond_coords (k₁ := 0) (k₂ := 1) (by decide) hdiam with ⟨hf0, hf1⟩
    fin_cases i
    · exact hf0
    · exact hf1
    · dsimp [fiveFormVec]; push_cast
      have : ((A : ℝ) / 2) * (ε / (2 * (A : ℝ))) = ε * (1 / 4 : ℝ) := by
        field_simp [show (A : ℝ) ≠ 0 by linarith]; ring
      rw [this]
      rcases hε with rfl | rfl
      · rw [one_mul]; exact quarter_le_distInt_of_mem_Icc (by norm_num) (by norm_num)
      · have : (-1 : ℝ) * (1 / 4) = -(1 / 4 : ℝ) := by ring
        rw [this, distInt_neg]; exact quarter_le_distInt_of_mem_Icc (by norm_num) (by norm_num)
    · dsimp [fiveFormVec]; push_cast
      have : ((B : ℝ) / 2) * (1 - 1 / (2 * (q : ℝ)) - ε / (2 * (B : ℝ))) = θ₀ - ε / 4 := by
        dsimp [θ₀]; field_simp [show (B : ℝ) ≠ 0 by linarith, show (q : ℝ) ≠ 0 by linarith]; ring
      rwa [this]
    · dsimp [fiveFormVec]; push_cast
      have hp_bound : 0 < (p : ℝ) / (2 * (A : ℝ)) ∧ (p : ℝ) / (2 * (A : ℝ)) ≤ 1 / 4 := by
        refine ⟨by positivity, ?_⟩
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have hq_bound : 0 < (q : ℝ) / (2 * (B : ℝ)) ∧ (q : ℝ) / (2 * (B : ℝ)) ≤ 1 / 4 := by
        refine ⟨by positivity, ?_⟩
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have heq : ((2 * (p : ℝ)) / 2) * (ε / (2 * (A : ℝ))) +
          ((2 * (q : ℝ)) / 2) * (1 - 1 / (2 * (q : ℝ)) - ε / (2 * (B : ℝ))) =
          (1 / 2 + ε * ((p : ℝ) / (2 * (A : ℝ)) - (q : ℝ) / (2 * (B : ℝ)))) +
            ((q - 1 : ℤ) : ℝ) := by
        push_cast
        field_simp [show (A : ℝ) ≠ 0 by linarith, show (B : ℝ) ≠ 0 by linarith,
          show (q : ℝ) ≠ 0 by linarith]
        ring
      rw [heq, distInt_add_int]
      rcases hε with rfl | rfl
      · exact quarter_le_distInt_of_mem_Icc (by linarith) (by linarith)
      · exact quarter_le_distInt_of_mem_Icc (by linarith) (by linarith)
  rcases distInt_pm_quarter θ₀ with hminus | hplus
  · exact ⟨1 / (2 * (A : ℝ)), 1 - 1 / (2 * (q : ℝ)) - 1 / (2 * (B : ℝ)),
      hfor_eps 1 (Or.inl rfl) hminus⟩
  · refine ⟨(-1 : ℝ) / (2 * (A : ℝ)), 1 - 1 / (2 * (q : ℝ)) - (-1 : ℝ) / (2 * (B : ℝ)),
      hfor_eps (-1) (Or.inr rfl) ?_⟩
    have : θ₀ - (-1 : ℝ) / 4 = θ₀ + 1 / 4 := by ring
    rwa [this]

/-- **Subcase `(A, B) = (1, 1)`**: achieves `≥ 1 / 4` unless `4 ∣ Cu ∧ 4 ∣ Cw` (**F2**). -/
private lemma fiveForm_caseC_A1_B1 {Cu Cw : ℤ} (hCu : 1 ≤ Cu) (hCw : 1 ≤ Cw) :
    FiveFormDichotomy (1 / 2) (1 / 2) ((Cu : ℚ) / 2) ((Cw : ℚ) / 2) := by
  by_cases hdiv : Cu % 4 = 0 ∧ Cw % 4 = 0
  · right
    obtain ⟨p, rfl⟩ : ∃ p : ℤ, Cu = 4 * p := ⟨Cu / 4, by omega⟩
    obtain ⟨q, rfl⟩ : ∃ q : ℤ, Cw = 4 * q := ⟨Cw / 4, by omega⟩
    have hpq : p ≠ 0 ∨ q ≠ 0 := Or.inl (by omega)
    have hcu_eq : (((4 * p : ℤ) : ℚ) / 2) = 2 * (p : ℚ) := by push_cast; ring
    have hcw_eq : (((4 * q : ℤ) : ℚ) / 2) = 2 * (q : ℚ) := by push_cast; ring
    rw [hcu_eq, hcw_eq]
    exact fiveForm_b2Ext_F2 hpq
  · left
    by_cases h1 : (Cu + 2 * Cw) % 4 ≠ 0
    · refine ⟨1 / 2, 1, fun i ↦ ?_⟩
      fin_cases i
      · dsimp [fiveFormVec]; norm_num
        exact quarter_le_distInt_of_mem_Icc (by norm_num) (by norm_num)
      · dsimp [fiveFormVec]; norm_num
        exact quarter_le_distInt_of_mem_Icc (by norm_num) (by norm_num)
      · dsimp [fiveFormVec]; push_cast
        have : ((1 : ℝ) / 2) * (1 / 2) = 1 / 4 := by ring
        rw [this]; exact quarter_le_distInt_of_mem_Icc (by norm_num) (by norm_num)
      · dsimp [fiveFormVec]; push_cast
        have : ((1 : ℝ) / 2) * 1 = 1 / 2 := by ring
        rw [this]; exact quarter_le_distInt_of_mem_Icc (by norm_num) (by norm_num)
      · dsimp [fiveFormVec]; push_cast
        have : ((Cu : ℝ) / 2) * (1 / 2) + ((Cw : ℝ) / 2) * 1 =
            ((Cu + 2 * Cw : ℤ) : ℝ) / ((4 : ℤ) : ℝ) := by push_cast; ring
        rw [this]
        exact quarter_le_distInt_div_of_emod (by norm_num) (by omega) (by omega)
    · have h2 : (2 * Cu + Cw) % 4 ≠ 0 := by omega
      refine ⟨1, 1 / 2, fun i ↦ ?_⟩
      fin_cases i
      · dsimp [fiveFormVec]
        have : ((1 / 2 : ℝ) - 1) / 2 = -(1 / 4 : ℝ) := by ring
        rw [this, distInt_neg]; exact quarter_le_distInt_of_mem_Icc (by norm_num) (by norm_num)
      · dsimp [fiveFormVec]
        have : ((1 / 2 : ℝ) + 1) / 2 = 3 / 4 := by ring
        rw [this]; exact quarter_le_distInt_of_mem_Icc (by norm_num) (by norm_num)
      · dsimp [fiveFormVec]; push_cast
        have : ((1 : ℝ) / 2) * 1 = 1 / 2 := by ring
        rw [this]; exact quarter_le_distInt_of_mem_Icc (by norm_num) (by norm_num)
      · dsimp [fiveFormVec]; push_cast
        have : ((1 : ℝ) / 2) * (1 / 2) = 1 / 4 := by ring
        rw [this]; exact quarter_le_distInt_of_mem_Icc (by norm_num) (by norm_num)
      · dsimp [fiveFormVec]; push_cast
        have : ((Cu : ℝ) / 2) * 1 + ((Cw : ℝ) / 2) * (1 / 2) =
            ((2 * Cu + Cw : ℤ) : ℝ) / ((4 : ℤ) : ℝ) := by push_cast; ring
        rw [this]
        exact quarter_le_distInt_div_of_emod (by norm_num) (by omega) (by omega)

private def a2b2Mod8Ok : Bool :=
  (List.range 8).all fun nu ↦
    (List.range 8).all fun nw ↦
      let ru : ℤ := nu
      let rw : ℤ := nw
      (decide (ru % 4 = 0 ∧ rw % 4 = 0 ∧ (ru + rw) % 8 = 0)) ||
      (decide (2 ≤ (ru + 3 * rw) % 8 ∧ (ru + 3 * rw) % 8 ≤ 6)) ||
      (decide (2 ≤ (-ru + 3 * rw) % 8 ∧ (-ru + 3 * rw) % 8 ≤ 6)) ||
      (decide (2 ≤ (3 * ru + rw) % 8 ∧ (3 * ru + rw) % 8 ≤ 6)) ||
      (decide (2 ≤ (3 * ru - rw) % 8 ∧ (3 * ru - rw) % 8 ≤ 6))

private lemma a2b2Mod8Ok_true : a2b2Mod8Ok = true := by decide

private lemma diamond_D10_le {u w : ℝ} (_hu1 : 1 / 2 ≤ u) (hu2 : u ≤ 1)
    (hw1 : 0 ≤ w) (hw2 : w ≤ u - 1 / 2) :
    |u - ((1 : ℤ) : ℝ)| + |w - ((0 : ℤ) : ℝ)| ≤ 1 / 2 := by
  push_cast
  rw [sub_zero, abs_of_nonpos (by linarith : u - 1 ≤ 0), abs_of_nonneg hw1]
  linarith

private lemma diamond_D10_le_symm {u w : ℝ} (hu1 : 1 ≤ u) (_hu2 : u ≤ 3 / 2)
    (hw1 : 0 ≤ w) (hw2 : u + w ≤ 3 / 2) :
    |u - ((1 : ℤ) : ℝ)| + |w - ((0 : ℤ) : ℝ)| ≤ 1 / 2 := by
  push_cast
  rw [sub_zero, abs_of_nonneg (by linarith : 0 ≤ u - 1), abs_of_nonneg hw1]
  linarith

/-- **Subcase `(A, B) = (2, 2)`**: achieves `≥ 1 / 4` unless `4 ∣ Cu ∧ 4 ∣ Cw ∧ 8 ∣ (Cu + Cw)` (**F1**). -/
private lemma fiveForm_caseC_A2_B2 {Cu Cw : ℤ} (hCu : 1 ≤ Cu) (hCw : 1 ≤ Cw) :
    FiveFormDichotomy ((2 : ℚ) / 2) ((2 : ℚ) / 2) ((Cu : ℚ) / 2) ((Cw : ℚ) / 2) := by
  by_cases hdiv : Cu % 4 = 0 ∧ Cw % 4 = 0 ∧ (Cu + Cw) % 8 = 0
  · right
    rcases hdiv with ⟨h1, h2, h3⟩
    obtain ⟨p, rfl⟩ : ∃ p : ℤ, Cu = 4 * p := ⟨Cu / 4, by omega⟩
    obtain ⟨q, rfl⟩ : ∃ q : ℤ, Cw = 4 * q := ⟨Cw / 4, by omega⟩
    obtain ⟨a, ha⟩ : ∃ a : ℤ, p + q = 2 * a := ⟨(p + q) / 2, by omega⟩
    have hpq : p ≠ 0 ∨ q ≠ 0 := Or.inl (by omega)
    have hα : ((2 : ℚ) / 2) = 1 := by norm_num
    have hcu_eq : (((4 * p : ℤ) : ℚ) / 2) = 2 * (p : ℚ) := by push_cast; ring
    have hcw_eq : (((4 * q : ℤ) : ℚ) / 2) = 2 * (q : ℚ) := by push_cast; ring
    rw [hα, hcu_eq, hcw_eq]
    exact fiveForm_b2Ext_F1 hpq ha
  · left
    -- Extract `(Cu % 8, Cw % 8)` from `a2b2Mod8Ok_true`:
    let nu : ℕ := (Cu % 8).toNat
    let nw : ℕ := (Cw % 8).toNat
    have hnu_eq : (nu : ℤ) = Cu % 8 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
    have hnw_eq : (nw : ℤ) = Cw % 8 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
    have hnu_lt : nu < 8 := by
      have : (nu : ℤ) < 8 := by rw [hnu_eq]; exact Int.emod_lt_of_pos _ (by norm_num)
      exact_mod_cast this
    have hnw_lt : nw < 8 := by
      have : (nw : ℤ) < 8 := by rw [hnw_eq]; exact Int.emod_lt_of_pos _ (by norm_num)
      exact_mod_cast this
    have hall := a2b2Mod8Ok_true
    dsimp [a2b2Mod8Ok] at hall
    rw [List.all_eq_true] at hall
    have h1 := hall nu (List.mem_range.mpr hnu_lt)
    rw [List.all_eq_true] at h1
    have h2 := h1 nw (List.mem_range.mpr hnw_lt)
    simp only [Bool.or_eq_true, decide_eq_true_eq, hnu_eq, hnw_eq] at h2
    have hlin_mod : ∀ a b : ℤ, (a * (Cu % 8) + b * (Cw % 8)) % 8 = (a * Cu + b * Cw) % 8 := by
      intro a b
      have hCu8 : Cu = 8 * (Cu / 8) + Cu % 8 := by omega
      have hCw8 : Cw = 8 * (Cw / 8) + Cw % 8 := by omega
      have : a * Cu + b * Cw = (a * (Cu % 8) + b * (Cw % 8)) + 8 * (a * (Cu / 8) + b * (Cw / 8)) := by
        linear_combination a * hCu8 + b * hCw8
      rw [this, Int.add_mul_emod_self_left]
    have hnot0 : ¬ ((Cu % 8) % 4 = 0 ∧ (Cw % 8) % 4 = 0 ∧ (Cu % 8 + Cw % 8) % 8 = 0) := by
      rintro ⟨hc1, hc2, hc3⟩
      apply hdiv
      refine ⟨by omega, by omega, ?_⟩
      have hsum := hlin_mod 1 1
      have h11 : 1 * (Cu % 8) + 1 * (Cw % 8) = Cu % 8 + Cw % 8 := by ring
      have h12 : 1 * Cu + 1 * Cw = Cu + Cw := by ring
      rw [h11, h12] at hsum
      omega
    have h4pts :
        (2 ≤ (Cu * 1 + Cw * 3) % 8 ∧ (Cu * 1 + Cw * 3) % 8 ≤ 6) ∨
        (2 ≤ (Cu * (-1) + Cw * 3) % 8 ∧ (Cu * (-1) + Cw * 3) % 8 ≤ 6) ∨
        (2 ≤ (Cu * 3 + Cw * 1) % 8 ∧ (Cu * 3 + Cw * 1) % 8 ≤ 6) ∨
        (2 ≤ (Cu * 3 + Cw * (-1)) % 8 ∧ (Cu * 3 + Cw * (-1)) % 8 ≤ 6) := by
      rcases h2 with (((h0 | hp1) | hp2) | hp3) | hp4
      · exact False.elim (hnot0 h0)
      · left
        have hm := hlin_mod 1 3
        have : 1 * Cu + 3 * Cw = Cu * 1 + Cw * 3 := by ring
        have : 1 * (Cu % 8) + 3 * (Cw % 8) = Cu % 8 + 3 * (Cw % 8) := by ring
        omega
      · right; left
        have hm := hlin_mod (-1) 3
        have : (-1) * Cu + 3 * Cw = Cu * (-1) + Cw * 3 := by ring
        have : (-1) * (Cu % 8) + 3 * (Cw % 8) = -(Cu % 8) + 3 * (Cw % 8) := by ring
        omega
      · right; right; left
        have hm := hlin_mod 3 1
        have : 3 * Cu + 1 * Cw = Cu * 3 + Cw * 1 := by ring
        have : 3 * (Cu % 8) + 1 * (Cw % 8) = 3 * (Cu % 8) + Cw % 8 := by ring
        omega
      · right; right; right
        have hm := hlin_mod 3 (-1)
        have : 3 * Cu + (-1) * Cw = Cu * 3 + Cw * (-1) := by ring
        have : 3 * (Cu % 8) + (-1) * (Cw % 8) = 3 * (Cu % 8) - Cw % 8 := by ring
        omega
    have hmk : ∀ (U W : ℤ), (|U| + |W - 4| ≤ 2 ∨ |U - 4| + |W| ≤ 2) →
        (U = 1 ∨ U = -1 ∨ U = 3) → (W = 1 ∨ W = -1 ∨ W = 3) →
        2 ≤ (Cu * U + Cw * W) % 8 → (Cu * U + Cw * W) % 8 ≤ 6 →
        ∀ i : Fin 5, 1 / 4 ≤ distInt (fiveFormVec ((2 : ℚ) / 2) ((2 : ℚ) / 2)
          ((Cu : ℚ) / 2) ((Cw : ℚ) / 2) ((U : ℝ) / 4) ((W : ℝ) / 4) i) := by
      intro U W hdiam hU hW hlo hhi i
      have hf01 : 1 / 4 ≤ distInt (((W : ℝ) / 4 - (U : ℝ) / 4) / 2) ∧
          1 / 4 ≤ distInt (((W : ℝ) / 4 + (U : ℝ) / 4) / 2) := by
        rcases hdiam with hd1 | hd2
        · apply distInt_diamond_coords (k₁ := 0) (k₂ := 1) (by decide)
          have hR : |(U : ℝ)| + |(W : ℝ) - 4| ≤ 2 := by exact_mod_cast hd1
          push_cast
          have h1 : |(U : ℝ) / 4 - 0| = |(U : ℝ)| / 4 := by
            rw [sub_zero, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          have h2 : |(W : ℝ) / 4 - 1| = |(W : ℝ) - 4| / 4 := by
            have : (W : ℝ) / 4 - 1 = ((W : ℝ) - 4) / 4 := by ring
            rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          linarith
        · apply distInt_diamond_coords (k₁ := 1) (k₂ := 0) (by decide)
          have hR : |(U : ℝ) - 4| + |(W : ℝ)| ≤ 2 := by exact_mod_cast hd2
          push_cast
          have h1 : |(U : ℝ) / 4 - 1| = |(U : ℝ) - 4| / 4 := by
            have : (U : ℝ) / 4 - 1 = ((U : ℝ) - 4) / 4 := by ring
            rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          have h2 : |(W : ℝ) / 4 - 0| = |(W : ℝ)| / 4 := by
            rw [sub_zero, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          linarith
      fin_cases i
      · exact hf01.1
      · exact hf01.2
      · dsimp [fiveFormVec]; push_cast
        have : ((2 : ℝ) / 2) * ((U : ℝ) / 4) = (U : ℝ) / ((4 : ℤ) : ℝ) := by push_cast; ring
        rw [this]
        exact quarter_le_distInt_div_of_emod (by norm_num) (by omega) (by omega)
      · dsimp [fiveFormVec]; push_cast
        have : ((2 : ℝ) / 2) * ((W : ℝ) / 4) = (W : ℝ) / ((4 : ℤ) : ℝ) := by push_cast; ring
        rw [this]
        exact quarter_le_distInt_div_of_emod (by norm_num) (by omega) (by omega)
      · dsimp [fiveFormVec]; push_cast
        have : ((Cu : ℝ) / 2) * ((U : ℝ) / 4) + ((Cw : ℝ) / 2) * ((W : ℝ) / 4) =
            ((Cu * U + Cw * W : ℤ) : ℝ) / ((8 : ℤ) : ℝ) := by push_cast; ring
        rw [this]
        exact quarter_le_distInt_div_of_emod (by norm_num) (by omega) (by omega)
    rcases h4pts with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · exact ⟨((1 : ℤ) : ℝ) / 4, ((3 : ℤ) : ℝ) / 4,
        hmk 1 3 (Or.inl (by decide)) (by decide) (by decide) hlo hhi⟩
    · exact ⟨((-1 : ℤ) : ℝ) / 4, ((3 : ℤ) : ℝ) / 4,
        hmk (-1) 3 (Or.inl (by decide)) (by decide) (by decide) hlo hhi⟩
    · exact ⟨((3 : ℤ) : ℝ) / 4, ((1 : ℤ) : ℝ) / 4,
        hmk 3 1 (Or.inr (by decide)) (by decide) (by decide) hlo hhi⟩
    · exact ⟨((3 : ℤ) : ℝ) / 4, ((-1 : ℤ) : ℝ) / 4,
        hmk 3 (-1) (Or.inr (by decide)) (by decide) (by decide) hlo hhi⟩

/-- **Subcase `A = 1, B ≥ 2`**: always achieves `≥ 1 / 4`. -/
private lemma fiveForm_caseC_A1_Bge2 {B Cu Cw : ℤ}
    (hB : 2 ≤ B) (hCu : 1 ≤ Cu) (hCw : 1 ≤ Cw) :
    ∃ u w : ℝ, ∀ i : Fin 5,
      1 / 4 ≤ distInt (fiveFormVec ((1 : ℚ) / 2) ((B : ℚ) / 2) ((Cu : ℚ) / 2) ((Cw : ℚ) / 2) u w i) := by
  have hBR : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hCuR : (1 : ℝ) ≤ (Cu : ℝ) := by exact_mod_cast hCu
  have hCwR : (1 : ℝ) ≤ (Cw : ℝ) := by exact_mod_cast hCw
  have h2B_pos : (0 : ℝ) < 2 * (B : ℝ) := by linarith
  have h12B_le : 1 / (2 * (B : ℝ)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ h2B_pos (by norm_num)]; linarith
  by_cases hhoriz : 2 * B ≤ Cu * (B - 1)
  · -- Horizontal segment in `D_{1, 0}`: `(1/2 + 1/(2B), 1/(2B)) → (3/2 - 1/(2B), 1/(2B))`:
    have hhorizR : 2 * (B : ℝ) ≤ (Cu : ℝ) * ((B : ℝ) - 1) := by exact_mod_cast hhoriz
    refine exists_witness_of_diamond_segment (k₁ := 1) (k₂ := 0) (nu := 0) (nw := 0) (by decide)
      (u₁ := 1 / 2 + 1 / (2 * (B : ℝ))) (w₁ := 1 / (2 * (B : ℝ)))
      (u₂ := 3 / 2 - 1 / (2 * (B : ℝ))) (w₂ := 1 / (2 * (B : ℝ)))
      (diamond_D10_le (by positivity |> fun h : (0 : ℝ) < 1 / (2 * (B : ℝ)) ↦ by linarith)
        (by linarith) (by positivity) (by linarith))
      (diamond_D10_le_symm (by linarith)
        (by positivity |> fun h : (0 : ℝ) < 1 / (2 * (B : ℝ)) ↦ by linarith)
        (by positivity) (by linarith))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · push_cast; have : (0 : ℝ) < 1 / (2 * (B : ℝ)) := by positivity
      linarith
    · push_cast; linarith
    · push_cast; linarith
    · push_cast; have : (0 : ℝ) < 1 / (2 * (B : ℝ)) := by positivity
      linarith
    · push_cast
      have : ((B : ℝ) / 2) * (1 / (2 * (B : ℝ))) = 1 / 4 := by
        field_simp [show (B : ℝ) ≠ 0 by linarith]; ring
      linarith
    · push_cast
      have : ((B : ℝ) / 2) * (1 / (2 * (B : ℝ))) = 1 / 4 := by
        field_simp [show (B : ℝ) ≠ 0 by linarith]; ring
      linarith
    · push_cast
      have : ((B : ℝ) / 2) * (1 / (2 * (B : ℝ))) = 1 / 4 := by
        field_simp [show (B : ℝ) ≠ 0 by linarith]; ring
      linarith
    · push_cast
      have : ((B : ℝ) / 2) * (1 / (2 * (B : ℝ))) = 1 / 4 := by
        field_simp [show (B : ℝ) ≠ 0 by linarith]; ring
      linarith
    · push_cast
      have hdiff : ((((Cu : ℝ) / 2) * (3 / 2 - 1 / (2 * (B : ℝ))) + ((Cw : ℝ) / 2) * (1 / (2 * (B : ℝ)))) -
          (((Cu : ℝ) / 2) * (1 / 2 + 1 / (2 * (B : ℝ))) + ((Cw : ℝ) / 2) * (1 / (2 * (B : ℝ))))) =
          ((Cu : ℝ) * ((B : ℝ) - 1)) / (2 * (B : ℝ)) := by
        field_simp [show (B : ℝ) ≠ 0 by linarith]; ring
      rw [hdiff, abs_of_nonneg (div_nonneg (by nlinarith) (by linarith))]
      rw [div_le_div_iff₀ (by norm_num) h2B_pos]; linarith
  · by_cases hvert : (3 ≤ B ∧ B ≤ Cw) ∨ (B = 2 ∧ 4 ≤ Cw)
    · -- Vertical segment in `D_{1, 0}`: `(1, 1/(2B)) → (1, min(3/(2B), 1/2))`:
      let w₂ : ℝ := min (3 / (2 * (B : ℝ))) (1 / 2)
      have hw₂_ge : 1 / (2 * (B : ℝ)) ≤ w₂ :=
        le_min (by rw [div_le_div_iff₀ h2B_pos h2B_pos]; linarith) (by linarith)
      have hw₂_pos : 0 ≤ w₂ := by
        have : (0 : ℝ) < 1 / (2 * (B : ℝ)) := by positivity
        linarith
      have hw₂_half : w₂ ≤ 1 / 2 := min_le_right _ _
      have hw₂_3B : w₂ ≤ 3 / (2 * (B : ℝ)) := min_le_left _ _
      refine exists_witness_of_diamond_segment (k₁ := 1) (k₂ := 0) (nu := 0) (nw := 0) (by decide)
        (u₁ := 1) (w₁ := 1 / (2 * (B : ℝ))) (u₂ := 1) (w₂ := w₂)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · push_cast; rw [sub_self, abs_zero, zero_add, sub_zero, abs_of_pos (by positivity)]; linarith
      · push_cast; rw [sub_self, abs_zero, zero_add, sub_zero, abs_of_nonneg hw₂_pos]; exact hw₂_half
      · push_cast; norm_num
      · push_cast; norm_num
      · push_cast; norm_num
      · push_cast; norm_num
      · push_cast
        have : ((B : ℝ) / 2) * (1 / (2 * (B : ℝ))) = 1 / 4 := by
          field_simp [show (B : ℝ) ≠ 0 by linarith]; ring
        linarith
      · push_cast
        have : ((B : ℝ) / 2) * (1 / (2 * (B : ℝ))) = 1 / 4 := by
          field_simp [show (B : ℝ) ≠ 0 by linarith]; ring
        linarith
      · push_cast
        have h1 : ((B : ℝ) / 2) * (1 / (2 * (B : ℝ))) ≤ ((B : ℝ) / 2) * w₂ :=
          mul_le_mul_of_nonneg_left hw₂_ge (by linarith)
        have : ((B : ℝ) / 2) * (1 / (2 * (B : ℝ))) = 1 / 4 := by
          field_simp [show (B : ℝ) ≠ 0 by linarith]; ring
        linarith
      · push_cast
        have h1 : ((B : ℝ) / 2) * w₂ ≤ ((B : ℝ) / 2) * (3 / (2 * (B : ℝ))) :=
          mul_le_mul_of_nonneg_left hw₂_3B (by linarith)
        have : ((B : ℝ) / 2) * (3 / (2 * (B : ℝ))) = 3 / 4 := by
          field_simp [show (B : ℝ) ≠ 0 by linarith]; ring
        linarith
      · push_cast
        have hdiff : ((((Cu : ℝ) / 2) * 1 + ((Cw : ℝ) / 2) * w₂) -
            (((Cu : ℝ) / 2) * 1 + ((Cw : ℝ) / 2) * (1 / (2 * (B : ℝ))))) =
            ((Cw : ℝ) / 2) * (w₂ - 1 / (2 * (B : ℝ))) := by ring
        rw [hdiff, abs_of_nonneg (by nlinarith)]
        rcases hvert with ⟨hB3, hBCw⟩ | ⟨rfl, hCw4⟩
        · have hB3R : (3 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB3
          have hBCwR : (B : ℝ) ≤ (Cw : ℝ) := by exact_mod_cast hBCw
          have hw₂_eq : w₂ = 3 / (2 * (B : ℝ)) :=
            min_eq_left (by rw [div_le_div_iff₀ h2B_pos (by norm_num)]; linarith)
          rw [hw₂_eq]
          have : ((Cw : ℝ) / 2) * (3 / (2 * (B : ℝ)) - 1 / (2 * (B : ℝ))) =
              (Cw : ℝ) / (2 * (B : ℝ)) := by field_simp [show (B : ℝ) ≠ 0 by linarith]; ring
          rw [this, div_le_div_iff₀ (by norm_num) h2B_pos]; linarith
        · push_cast at hCwR ⊢
          have hCw4R : (4 : ℝ) ≤ (Cw : ℝ) := by exact_mod_cast hCw4
          have hw₂_eq : w₂ = 1 / 2 := by dsimp [w₂]; norm_num
          rw [hw₂_eq]; nlinarith
    · -- Remaining small `(Cu, Cw)` cases:
      by_cases hCu_odd_le : Cu % 2 = 1 ∧ Cw ≤ B
      · -- Point `(1, 1 / (2B))` in `D_{1, 0}`:
        obtain ⟨k, rfl⟩ : ∃ k : ℤ, Cu = 2 * k + 1 := ⟨Cu / 2, by omega⟩
        have hCwB : (Cw : ℝ) ≤ (B : ℝ) := by exact_mod_cast hCu_odd_le.2
        have hd : |(1 : ℝ) - ((1 : ℤ) : ℝ)| + |1 / (2 * (B : ℝ)) - ((0 : ℤ) : ℝ)| ≤ 1 / 2 := by
          push_cast; rw [sub_self, abs_zero, zero_add, sub_zero, abs_of_pos (by positivity)]; linarith
        rcases distInt_diamond_coords (k₁ := 1) (k₂ := 0) (by decide) hd with ⟨hf0, hf1⟩
        refine ⟨1, 1 / (2 * (B : ℝ)), fun i ↦ ?_⟩
        fin_cases i
        · exact hf0
        · exact hf1
        · dsimp [fiveFormVec]; push_cast
          have : ((1 : ℝ) / 2) * 1 = 1 / 2 := by ring
          rw [this]; exact quarter_le_distInt_of_mem_Icc (by norm_num) (by norm_num)
        · dsimp [fiveFormVec]; push_cast
          have : ((B : ℝ) / 2) * (1 / (2 * (B : ℝ))) = 1 / 4 := by
            field_simp [show (B : ℝ) ≠ 0 by linarith]; ring
          rw [this]; exact quarter_le_distInt_of_mem_Icc (by norm_num) (by norm_num)
        · dsimp [fiveFormVec]; push_cast
          have hcw_bound : 0 < (Cw : ℝ) / (4 * (B : ℝ)) ∧ (Cw : ℝ) / (4 * (B : ℝ)) ≤ 1 / 4 := by
            refine ⟨by positivity, ?_⟩
            rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
          have heq : (((2 * (k : ℝ) + 1) / 2) * 1 + ((Cw : ℝ) / 2) * (1 / (2 * (B : ℝ)))) =
              (1 / 2 + (Cw : ℝ) / (4 * (B : ℝ))) + (k : ℝ) := by
            field_simp [show (B : ℝ) ≠ 0 by linarith]; ring
          rw [heq, distInt_add_int]
          exact quarter_le_distInt_of_mem_Icc (by linarith) (by linarith)
      · by_cases hCu2 : Cu = 2
        · -- `Cu = 2` (since `Cu * (B - 1) < 2B`, and `Cw ≤ 2B` since if `B=2`, `Cw ≤ 3 ≤ 4`, if `B≥3`, `Cw < B`):
          subst hCu2
          have hCw_2B : Cw ≤ 2 * B := by omega
          have hCw2BR : (Cw : ℝ) ≤ 2 * (B : ℝ) := by exact_mod_cast hCw_2B
          have hd : |(3 / 4 : ℝ) - ((1 : ℤ) : ℝ)| + |-(1 / (2 * (B : ℝ))) - ((0 : ℤ) : ℝ)| ≤ 1 / 2 := by
            push_cast
            have h1 : |(3 / 4 : ℝ) - 1| = 1 / 4 := by norm_num
            have h2 : |-(1 / (2 * (B : ℝ))) - 0| = 1 / (2 * (B : ℝ)) := by
              rw [sub_zero, abs_neg, abs_of_pos (by positivity)]
            linarith
          rcases distInt_diamond_coords (k₁ := 1) (k₂ := 0) (by decide) hd with ⟨hf0, hf1⟩
          refine ⟨3 / 4, -(1 / (2 * (B : ℝ))), fun i ↦ ?_⟩
          fin_cases i
          · exact hf0
          · exact hf1
          · dsimp [fiveFormVec]; push_cast
            have : ((1 : ℝ) / 2) * (3 / 4) = 3 / 8 := by ring
            rw [this]; exact quarter_le_distInt_of_mem_Icc (by norm_num) (by norm_num)
          · dsimp [fiveFormVec]; push_cast
            have : ((B : ℝ) / 2) * (-(1 / (2 * (B : ℝ)))) = -(1 / 4 : ℝ) := by
              field_simp [show (B : ℝ) ≠ 0 by linarith]; ring
            rw [this, distInt_neg]; exact quarter_le_distInt_of_mem_Icc (by norm_num) (by norm_num)
          · dsimp [fiveFormVec]; push_cast
            have hcw_bound : 0 < (Cw : ℝ) / (4 * (B : ℝ)) ∧ (Cw : ℝ) / (4 * (B : ℝ)) ≤ 1 / 2 := by
              refine ⟨by positivity, ?_⟩
              rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
            have : ((2 : ℝ) / 2) * (3 / 4) + ((Cw : ℝ) / 2) * (-(1 / (2 * (B : ℝ)))) =
                3 / 4 - (Cw : ℝ) / (4 * (B : ℝ)) := by
              field_simp [show (B : ℝ) ≠ 0 by linarith]; ring
            rw [this]; exact quarter_le_distInt_of_mem_Icc (by linarith) (by linarith)
        · -- Only remaining tuples: `B = 2, Cw = 3, Cu ∈ {1, 3}`!
          have hB2_or_Cu2 : (B = 2 ∧ Cu ≤ 3) ∨ Cu ≤ 2 := by
            by_cases hB2 : B = 2
            · subst hB2; exact Or.inl ⟨rfl, by omega⟩
            · right
              by_contra hCu_ge3
              have hB3 : 3 ≤ B := by omega
              have hCu3 : 3 ≤ Cu := by omega
              exact hhoriz (by nlinarith)
          have hfin : B = 2 ∧ Cw = 3 ∧ (Cu = 1 ∨ Cu = 3) := by omega
          rcases hfin with ⟨rfl, rfl, rfl | rfl⟩
          · -- `(A, B, Cu, Cw) = (1, 2, 1, 3)`: `(u, w) = (3 / 4, 1 / 4)`:
            refine ⟨3 / 4, 1 / 4, fun i ↦ ?_⟩
            fin_cases i
            · dsimp [fiveFormVec]
              have : ((1 / 4 : ℝ) - 3 / 4) / 2 = -(1 / 4 : ℝ) := by ring
              rw [this, distInt_neg]; exact quarter_le_distInt_of_mem_Icc (by norm_num) (by norm_num)
            · dsimp [fiveFormVec]
              have : ((1 / 4 : ℝ) + 3 / 4) / 2 = 1 / 2 := by ring
              rw [this]; exact quarter_le_distInt_of_mem_Icc (by norm_num) (by norm_num)
            · dsimp [fiveFormVec]; push_cast
              have : ((1 : ℝ) / 2) * (3 / 4) = 3 / 8 := by ring
              rw [this]; exact quarter_le_distInt_of_mem_Icc (by norm_num) (by norm_num)
            · dsimp [fiveFormVec]; push_cast
              have : ((2 : ℝ) / 2) * (1 / 4) = 1 / 4 := by ring
              rw [this]; exact quarter_le_distInt_of_mem_Icc (by norm_num) (by norm_num)
            · dsimp [fiveFormVec]; push_cast
              have : ((1 : ℝ) / 2) * (3 / 4) + ((3 : ℝ) / 2) * (1 / 4) = 3 / 4 := by ring
              rw [this]; exact quarter_le_distInt_of_mem_Icc (by norm_num) (by norm_num)
          · -- `(A, B, Cu, Cw) = (1, 2, 3, 3)`: `(u, w) = (5 / 4, 1 / 4)`:
            refine ⟨5 / 4, 1 / 4, fun i ↦ ?_⟩
            fin_cases i
            · dsimp [fiveFormVec]
              have : ((1 / 4 : ℝ) - 5 / 4) / 2 = -(1 / 2 : ℝ) := by ring
              rw [this, distInt_neg]; exact quarter_le_distInt_of_mem_Icc (by norm_num) (by norm_num)
            · dsimp [fiveFormVec]
              have : ((1 / 4 : ℝ) + 5 / 4) / 2 = 3 / 4 := by ring
              rw [this]; exact quarter_le_distInt_of_mem_Icc (by norm_num) (by norm_num)
            · dsimp [fiveFormVec]; push_cast
              have : ((1 : ℝ) / 2) * (5 / 4) = 5 / 8 := by ring
              rw [this]; exact quarter_le_distInt_of_mem_Icc (by norm_num) (by norm_num)
            · dsimp [fiveFormVec]; push_cast
              have : ((2 : ℝ) / 2) * (1 / 4) = 1 / 4 := by ring
              rw [this]; exact quarter_le_distInt_of_mem_Icc (by norm_num) (by norm_num)
            · dsimp [fiveFormVec]; push_cast
              have : ((3 : ℝ) / 2) * (5 / 4) + ((3 : ℝ) / 2) * (1 / 4) =
                  (1 / 4 : ℝ) + ((2 : ℤ) : ℝ) := by push_cast; ring
              rw [this, distInt_add_int]
              exact quarter_le_distInt_of_mem_Icc (by norm_num) (by norm_num)

private def box240InQuarter (n : ℤ) : Bool :=
  decide (60 ≤ n % 240 ∧ n % 240 ≤ 180)

private def boxPtOk (A B Cu Cw U W : ℤ) : Bool :=
  box240InQuarter (W - U) &&
  box240InQuarter (W + U) &&
  box240InQuarter (A * U) &&
  box240InQuarter (B * W) &&
  box240InQuarter (Cu * U + Cw * W)

private def boxWitnessPts : List (ℤ × ℤ) :=
  [(-30, 120), (30, 105), (90, 30), (120, -20), (90, 15), (100, 20),
   (20, 108), (45, 105), (-45, 108), (-20, 120), (-20, 110), (-30, 90), (-15, 120)]

private def boxABList : List (ℤ × ℤ) :=
  [(2, 3), (2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (4, 4), (4, 5), (5, 5)]

private def boxCList : List ℤ :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]

private def boxAllOk : Bool :=
  boxABList.all fun p ↦
    boxCList.all fun Cu ↦
      boxCList.all fun Cw ↦
        boxWitnessPts.any fun q ↦ boxPtOk p.1 p.2 Cu Cw q.1 q.2

private lemma boxAllOk_true : boxAllOk = true := by decide

/-- **Finite Box (`2 ≤ A ≤ B ≤ 5`, `(A, B) ≠ (2, 2)`, `1 ≤ Cu ≤ 10`, `1 ≤ Cw ≤ 10`)**:
covered by the `13`-point rational certificate `(U / 120, W / 120)` checked via kernel `decide`. -/
private lemma fiveForm_caseC_box_small {A B Cu Cw : ℤ}
    (hA : 2 ≤ A) (hAB : A ≤ B) (hB : B ≤ 5) (hne22 : ¬ (A = 2 ∧ B = 2))
    (hCu1 : 1 ≤ Cu) (hCu10 : Cu ≤ 10) (hCw1 : 1 ≤ Cw) (hCw10 : Cw ≤ 10) :
    ∃ u w : ℝ, ∀ i : Fin 5,
      1 / 4 ≤ distInt (fiveFormVec ((A : ℚ) / 2) ((B : ℚ) / 2) ((Cu : ℚ) / 2) ((Cw : ℚ) / 2) u w i) := by
  have hmemAB : (A, B) ∈ boxABList := by
    dsimp [boxABList]; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]; omega
  have hmemCu : Cu ∈ boxCList := by
    dsimp [boxCList]; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hmemCw : Cw ∈ boxCList := by
    dsimp [boxCList]; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hall := boxAllOk_true
  dsimp [boxAllOk] at hall
  rw [List.all_eq_true] at hall
  have h1 := hall (A, B) hmemAB
  rw [List.all_eq_true] at h1
  have h2 := h1 Cu hmemCu
  rw [List.all_eq_true] at h2
  have h3 := h2 Cw hmemCw
  rw [List.any_eq_true] at h3
  rcases h3 with ⟨⟨U, W⟩, _, hok⟩
  dsimp [boxPtOk, box240InQuarter] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨h0, h1'⟩, h2'⟩, h3'⟩, h4'⟩
  refine ⟨(U : ℝ) / 120, (W : ℝ) / 120, fun i ↦ ?_⟩
  fin_cases i
  · dsimp [fiveFormVec]
    have : ((W : ℝ) / 120 - (U : ℝ) / 120) / 2 = ((W - U : ℤ) : ℝ) / ((240 : ℤ) : ℝ) := by
      push_cast; ring
    rw [this]; exact quarter_le_distInt_div_of_emod (by norm_num) (by omega) (by omega)
  · dsimp [fiveFormVec]
    have : ((W : ℝ) / 120 + (U : ℝ) / 120) / 2 = ((W + U : ℤ) : ℝ) / ((240 : ℤ) : ℝ) := by
      push_cast; ring
    rw [this]; exact quarter_le_distInt_div_of_emod (by norm_num) (by omega) (by omega)
  · dsimp [fiveFormVec]; push_cast
    have : ((A : ℝ) / 2) * ((U : ℝ) / 120) = ((A * U : ℤ) : ℝ) / ((240 : ℤ) : ℝ) := by
      push_cast; ring
    rw [this]; exact quarter_le_distInt_div_of_emod (by norm_num) (by omega) (by omega)
  · dsimp [fiveFormVec]; push_cast
    have : ((B : ℝ) / 2) * ((W : ℝ) / 120) = ((B * W : ℤ) : ℝ) / ((240 : ℤ) : ℝ) := by
      push_cast; ring
    rw [this]; exact quarter_le_distInt_div_of_emod (by norm_num) (by omega) (by omega)
  · dsimp [fiveFormVec]; push_cast
    have : ((Cu : ℝ) / 2) * ((U : ℝ) / 120) + ((Cw : ℝ) / 2) * ((W : ℝ) / 120) =
        ((Cu * U + Cw * W : ℤ) : ℝ) / ((240 : ℤ) : ℝ) := by
      push_cast; ring
    rw [this]; exact quarter_le_distInt_div_of_emod (by norm_num) (by omega) (by omega)

/-- **Large-Coefficient Strip (`2 ≤ A ≤ B ≤ 5`, `(A, B) ≠ (2, 2)`, `11 ≤ Cu ∨ 11 ≤ Cw`)**:
covered by explicit diamond-box segments. -/
private lemma fiveForm_caseC_box_large {A B Cu Cw : ℤ}
    (hA : 2 ≤ A) (hAB : A ≤ B) (hB : B ≤ 5) (hne22 : ¬ (A = 2 ∧ B = 2))
    (hCu : 1 ≤ Cu) (hCw : 1 ≤ Cw) (hlarge : 11 ≤ Cu ∨ 11 ≤ Cw) :
    ∃ u w : ℝ, ∀ i : Fin 5,
      1 / 4 ≤ distInt (fiveFormVec ((A : ℚ) / 2) ((B : ℚ) / 2) ((Cu : ℚ) / 2) ((Cw : ℚ) / 2) u w i) := by
  have hAR : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hBR5 : (B : ℝ) ≤ 5 := by exact_mod_cast hB
  have hAR5 : (A : ℝ) ≤ 5 := by exact_mod_cast (le_trans hAB hB)
  have hCuR : (1 : ℝ) ≤ (Cu : ℝ) := by exact_mod_cast hCu
  have hCwR : (1 : ℝ) ≤ (Cw : ℝ) := by exact_mod_cast hCw
  by_cases h23 : A = 2 ∧ B = 3
  · rcases h23 with ⟨rfl, rfl⟩
    rcases hlarge with hCu11 | hCw11
    · -- `(A, B) = (2, 3), 11 ≤ Cu`: segment `(1/4, 5/6) → (1/3, 1)` in `D_{0, 1}`:
      have hCu11R : (11 : ℝ) ≤ (Cu : ℝ) := by exact_mod_cast hCu11
      refine exists_witness_of_diamond_segment (k₁ := 0) (k₂ := 1) (nu := 0) (nw := 1) (by decide)
        (u₁ := 1 / 4) (w₁ := 5 / 6) (u₂ := 1 / 3) (w₂ := 1)
        (by push_cast; norm_num) (by push_cast; norm_num)
        (by push_cast; norm_num) (by push_cast; norm_num)
        (by push_cast; norm_num) (by push_cast; norm_num)
        (by push_cast; norm_num) (by push_cast; norm_num)
        (by push_cast; norm_num) (by push_cast; norm_num) ?_
      push_cast
      have : ((((Cu : ℝ) / 2) * (1 / 3) + ((Cw : ℝ) / 2) * 1) -
          (((Cu : ℝ) / 2) * (1 / 4) + ((Cw : ℝ) / 2) * (5 / 6))) =
          (Cu : ℝ) / 24 + (Cw : ℝ) / 12 := by ring
      rw [this, abs_of_nonneg (by linarith)]; linarith
    · -- `(A, B) = (2, 3), 11 ≤ Cw`: segment `(1/4, 5/6) → (1/4, 7/6)` in `D_{0, 1}`:
      have hCw11R : (11 : ℝ) ≤ (Cw : ℝ) := by exact_mod_cast hCw11
      refine exists_witness_of_diamond_segment (k₁ := 0) (k₂ := 1) (nu := 0) (nw := 1) (by decide)
        (u₁ := 1 / 4) (w₁ := 5 / 6) (u₂ := 1 / 4) (w₂ := 7 / 6)
        (by push_cast; norm_num) (by push_cast; norm_num)
        (by push_cast; norm_num) (by push_cast; norm_num)
        (by push_cast; norm_num) (by push_cast; norm_num)
        (by push_cast; norm_num) (by push_cast; norm_num)
        (by push_cast; norm_num) (by push_cast; norm_num) ?_
      push_cast
      have : ((((Cu : ℝ) / 2) * (1 / 4) + ((Cw : ℝ) / 2) * (7 / 6)) -
          (((Cu : ℝ) / 2) * (1 / 4) + ((Cw : ℝ) / 2) * (5 / 6))) = (Cw : ℝ) / 6 := by ring
      rw [this, abs_of_nonneg (by linarith)]; linarith
  · -- Now `(A, B) ∈ {(2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (4, 4), (4, 5), (5, 5)}`:
    -- Notice `1 / (2 * A) + 1 / (2 * B) ≤ 1 / 4 + 1 / 8 = 3 / 8` (for `A = 2, B ≥ 4`) or
    -- `≤ 1 / 6 + 1 / 6 = 1 / 3` (for `A ≥ 3, B ≥ 3`), so ALWAYS `1 / (2 * A) + 1 / (2 * B) ≤ 3 / 8`!
    have hB3 : 3 ≤ B := by omega
    have hBR3 : (3 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB3
    have hsum_38 : 1 / (2 * (A : ℝ)) + 1 / (2 * (B : ℝ)) ≤ 3 / 8 := by
      by_cases hA2 : A = 2
      · have hB4 : (4 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (by omega : 4 ≤ B)
        subst hA2; push_cast
        have : 1 / (2 * (B : ℝ)) ≤ 1 / 8 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        linarith
      · have hA3R : (3 : ℝ) ≤ (A : ℝ) := by exact_mod_cast (by omega : 3 ≤ A)
        have h1 : 1 / (2 * (A : ℝ)) ≤ 1 / 6 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        have h2 : 1 / (2 * (B : ℝ)) ≤ 1 / 6 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        linarith
    rcases hlarge with hCu11 | hCw11
    · -- Horizontal segment in `D_{0, 1}` at `w₀ = 1 - 1 / (2B)`:
      have hCu11R : (11 : ℝ) ≤ (Cu : ℝ) := by exact_mod_cast hCu11
      let nw : ℤ := (B - 1) / 2
      have hnw_bounds : 2 * (nw : ℝ) + 1 ≤ (B : ℝ) ∧ (B : ℝ) ≤ 2 * (nw : ℝ) + 2 := by
        constructor <;> exact_mod_cast (by dsimp [nw]; omega)
      let w₀ : ℝ := 1 - 1 / (2 * (B : ℝ))
      let u₁ : ℝ := 1 / (2 * (A : ℝ))
      let u₂ : ℝ := min (3 / (2 * (A : ℝ))) (1 / 2 - 1 / (2 * (B : ℝ)))
      have hu₂_sub : 1 / 10 ≤ u₂ - u₁ := by
        rcases min_choice (3 / (2 * (A : ℝ))) (1 / 2 - 1 / (2 * (B : ℝ))) with hm | hm
        · change u₂ = _ at hm; rw [hm]; dsimp [u₁]
          have : 3 / (2 * (A : ℝ)) - 1 / (2 * (A : ℝ)) = 1 / (A : ℝ) := by
            field_simp [show (A : ℝ) ≠ 0 by linarith]; ring
          rw [this, div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
        · change u₂ = _ at hm; rw [hm]; dsimp [u₁]; linarith
      have hu₂_pos : 0 ≤ u₂ := by
        have : (0 : ℝ) < u₁ := by dsimp [u₁]; positivity
        linarith
      have hw₀_val : ((B : ℝ) / 2) * w₀ = (B : ℝ) / 2 - 1 / 4 := by
        dsimp [w₀]; field_simp [show (B : ℝ) ≠ 0 by linarith]; ring
      refine exists_witness_of_diamond_segment (k₁ := 0) (k₂ := 1) (nu := 0) (nw := nw) (by decide)
        (u₁ := u₁) (w₁ := w₀) (u₂ := u₂) (w₂ := w₀)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · push_cast; rw [sub_zero, abs_of_pos (by dsimp [u₁]; positivity)]
        have : w₀ - 1 = -(1 / (2 * (B : ℝ))) := by dsimp [w₀]; ring
        rw [this, abs_neg, abs_of_pos (by positivity)]; dsimp [u₁]; linarith
      · push_cast; rw [sub_zero, abs_of_nonneg hu₂_pos]
        have : w₀ - 1 = -(1 / (2 * (B : ℝ))) := by dsimp [w₀]; ring
        rw [this, abs_neg, abs_of_pos (by positivity)]
        have : u₂ ≤ 1 / 2 - 1 / (2 * (B : ℝ)) := min_le_right _ _
        linarith
      · push_cast; dsimp [u₁]
        have : ((A : ℝ) / 2) * (1 / (2 * (A : ℝ))) = 1 / 4 := by
          field_simp [show (A : ℝ) ≠ 0 by linarith]; ring
        linarith
      · push_cast; dsimp [u₁]
        have : ((A : ℝ) / 2) * (1 / (2 * (A : ℝ))) = 1 / 4 := by
          field_simp [show (A : ℝ) ≠ 0 by linarith]; ring
        linarith
      · push_cast
        have h1 : ((A : ℝ) / 2) * u₁ ≤ ((A : ℝ) / 2) * u₂ :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have : ((A : ℝ) / 2) * u₁ = 1 / 4 := by
          dsimp [u₁]; field_simp [show (A : ℝ) ≠ 0 by linarith]; ring
        linarith
      · push_cast
        have h1 : ((A : ℝ) / 2) * u₂ ≤ ((A : ℝ) / 2) * (3 / (2 * (A : ℝ))) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
        have : ((A : ℝ) / 2) * (3 / (2 * (A : ℝ))) = 3 / 4 := by
          field_simp [show (A : ℝ) ≠ 0 by linarith]; ring
        linarith
      · push_cast; rw [hw₀_val]; linarith
      · push_cast; rw [hw₀_val]; linarith
      · push_cast; rw [hw₀_val]; linarith
      · push_cast; rw [hw₀_val]; linarith
      · push_cast
        have : ((((Cu : ℝ) / 2) * u₂ + ((Cw : ℝ) / 2) * w₀) -
            (((Cu : ℝ) / 2) * u₁ + ((Cw : ℝ) / 2) * w₀)) = ((Cu : ℝ) / 2) * (u₂ - u₁) := by ring
        rw [this, abs_of_nonneg (by nlinarith)]; nlinarith
    · -- Vertical segment in `D_{1, 0}` at `u₀ = 1 - 1 / (2A)`:
      have hCw11R : (11 : ℝ) ≤ (Cw : ℝ) := by exact_mod_cast hCw11
      let nu : ℤ := (A - 1) / 2
      have hnu_bounds : 2 * (nu : ℝ) + 1 ≤ (A : ℝ) ∧ (A : ℝ) ≤ 2 * (nu : ℝ) + 2 := by
        constructor <;> exact_mod_cast (by dsimp [nu]; omega)
      let u₀ : ℝ := 1 - 1 / (2 * (A : ℝ))
      let w₁ : ℝ := 1 / (2 * (B : ℝ))
      let w₂ : ℝ := min (3 / (2 * (B : ℝ))) (1 / 2 - 1 / (2 * (A : ℝ)))
      have hw₂_sub : 1 / 10 ≤ w₂ - w₁ := by
        rcases min_choice (3 / (2 * (B : ℝ))) (1 / 2 - 1 / (2 * (A : ℝ))) with hm | hm
        · change w₂ = _ at hm; rw [hm]; dsimp [w₁]
          have : 3 / (2 * (B : ℝ)) - 1 / (2 * (B : ℝ)) = 1 / (B : ℝ) := by
            field_simp [show (B : ℝ) ≠ 0 by linarith]; ring
          rw [this, div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
        · change w₂ = _ at hm; rw [hm]; dsimp [w₁]; linarith
      have hw₂_pos : 0 ≤ w₂ := by
        have : (0 : ℝ) < w₁ := by dsimp [w₁]; positivity
        linarith
      have hu₀_val : ((A : ℝ) / 2) * u₀ = (A : ℝ) / 2 - 1 / 4 := by
        dsimp [u₀]; field_simp [show (A : ℝ) ≠ 0 by linarith]; ring
      have h12A_pos : (0 : ℝ) < 1 / (2 * (A : ℝ)) := by positivity
      have h12A_le4 : 1 / (2 * (A : ℝ)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      refine exists_witness_of_diamond_segment (k₁ := 1) (k₂ := 0) (nu := nu) (nw := 0) (by decide)
        (u₁ := u₀) (w₁ := w₁) (u₂ := u₀) (w₂ := w₂)
        (diamond_D10_le (by dsimp [u₀]; linarith) (by dsimp [u₀]; linarith)
          (by dsimp [w₁]; positivity) (by dsimp [u₀, w₁]; linarith))
        (diamond_D10_le (by dsimp [u₀]; linarith) (by dsimp [u₀]; linarith)
          hw₂_pos (by have : w₂ ≤ 1 / 2 - 1 / (2 * (A : ℝ)) := min_le_right _ _; dsimp [u₀]; linarith))
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · push_cast; rw [hu₀_val]; linarith
      · push_cast; rw [hu₀_val]; linarith
      · push_cast; rw [hu₀_val]; linarith
      · push_cast; rw [hu₀_val]; linarith
      · push_cast; dsimp [w₁]
        have : ((B : ℝ) / 2) * (1 / (2 * (B : ℝ))) = 1 / 4 := by
          field_simp [show (B : ℝ) ≠ 0 by linarith]; ring
        linarith
      · push_cast; dsimp [w₁]
        have : ((B : ℝ) / 2) * (1 / (2 * (B : ℝ))) = 1 / 4 := by
          field_simp [show (B : ℝ) ≠ 0 by linarith]; ring
        linarith
      · push_cast
        have h1 : ((B : ℝ) / 2) * w₁ ≤ ((B : ℝ) / 2) * w₂ :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have : ((B : ℝ) / 2) * w₁ = 1 / 4 := by
          dsimp [w₁]; field_simp [show (B : ℝ) ≠ 0 by linarith]; ring
        linarith
      · push_cast
        have h1 : ((B : ℝ) / 2) * w₂ ≤ ((B : ℝ) / 2) * (3 / (2 * (B : ℝ))) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
        have : ((B : ℝ) / 2) * (3 / (2 * (B : ℝ))) = 3 / 4 := by
          field_simp [show (B : ℝ) ≠ 0 by linarith]; ring
        linarith
      · push_cast
        have : ((((Cu : ℝ) / 2) * u₀ + ((Cw : ℝ) / 2) * w₂) -
            (((Cu : ℝ) / 2) * u₀ + ((Cw : ℝ) / 2) * w₁)) = ((Cw : ℝ) / 2) * (w₂ - w₁) := by ring
        rw [this, abs_of_nonneg (by nlinarith)]; nlinarith

/-- **Subcase `A = 2, B ≥ 6`**: achieves `≥ 1 / 4` unless `Cu = 3, Cw = 1, 8 ∣ B` (**F3b**). -/
private lemma fiveForm_caseC_A2_Bge6 {B Cu Cw : ℤ}
    (hB : 6 ≤ B) (hCu : 1 ≤ Cu) (hCw : 1 ≤ Cw) :
    FiveFormDichotomy ((2 : ℚ) / 2) ((B : ℚ) / 2) ((Cu : ℚ) / 2) ((Cw : ℚ) / 2) := by
  have hBR : (6 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hCuR : (1 : ℝ) ≤ (Cu : ℝ) := by exact_mod_cast hCu
  have hCwR : (1 : ℝ) ≤ (Cw : ℝ) := by exact_mod_cast hCw
  have h2B_pos : (0 : ℝ) < 2 * (B : ℝ) := by linarith
  have h12B_le : 1 / (2 * (B : ℝ)) ≤ 1 / 12 := by
    rw [div_le_div_iff₀ h2B_pos (by norm_num)]; linarith
  have h32B_le : 3 / (2 * (B : ℝ)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ h2B_pos (by norm_num)]; linarith
  by_cases hCw_ge_B : B ≤ Cw
  · -- Vertical segment in `D_{1, 0}`: `(3/4, 1/(2B)) → (3/4, 3/(2B))`:
    left
    have hBCwR : (B : ℝ) ≤ (Cw : ℝ) := by exact_mod_cast hCw_ge_B
    refine exists_witness_of_diamond_segment (k₁ := 1) (k₂ := 0) (nu := 0) (nw := 0) (by decide)
      (u₁ := 3 / 4) (w₁ := 1 / (2 * (B : ℝ))) (u₂ := 3 / 4) (w₂ := 3 / (2 * (B : ℝ)))
      (diamond_D10_le (by norm_num) (by norm_num) (by positivity) (by linarith))
      (diamond_D10_le (by norm_num) (by norm_num) (by positivity) (by linarith))
      (by push_cast; norm_num) (by push_cast; norm_num)
      (by push_cast; norm_num) (by push_cast; norm_num) ?_ ?_ ?_ ?_ ?_
    · push_cast
      have : ((B : ℝ) / 2) * (1 / (2 * (B : ℝ))) = 1 / 4 := by
        field_simp [show (B : ℝ) ≠ 0 by linarith]; ring
      linarith
    · push_cast
      have : ((B : ℝ) / 2) * (1 / (2 * (B : ℝ))) = 1 / 4 := by
        field_simp [show (B : ℝ) ≠ 0 by linarith]; ring
      linarith
    · push_cast
      have : ((B : ℝ) / 2) * (3 / (2 * (B : ℝ))) = 3 / 4 := by
        field_simp [show (B : ℝ) ≠ 0 by linarith]; ring
      linarith
    · push_cast
      have : ((B : ℝ) / 2) * (3 / (2 * (B : ℝ))) = 3 / 4 := by
        field_simp [show (B : ℝ) ≠ 0 by linarith]; ring
      linarith
    · push_cast
      have : ((((Cu : ℝ) / 2) * (3 / 4) + ((Cw : ℝ) / 2) * (3 / (2 * (B : ℝ)))) -
          (((Cu : ℝ) / 2) * (3 / 4) + ((Cw : ℝ) / 2) * (1 / (2 * (B : ℝ))))) =
          (Cw : ℝ) / (2 * (B : ℝ)) := by field_simp [show (B : ℝ) ≠ 0 by linarith]; ring
      rw [this, abs_of_pos (by positivity), div_le_div_iff₀ (by norm_num) h2B_pos]; linarith
  · have hCw_lt_B : Cw < B := not_le.mp hCw_ge_B
    have hCw_lt_BR : (Cw : ℝ) < (B : ℝ) := by exact_mod_cast hCw_lt_B
    by_cases hdiag : 5 ≤ Cu ∨ (Cu = 4 ∧ 2 ≤ Cw)
    · -- Diagonal segment in `D_{1, 0}`: `(1/2 + 1/(2B), 1/(2B)) → (3/4, 3/(2B))`:
      left
      have h12B_pos : (0 : ℝ) < 1 / (2 * (B : ℝ)) := div_pos one_pos h2B_pos
      refine exists_witness_of_diamond_segment (k₁ := 1) (k₂ := 0) (nu := 0) (nw := 0) (by decide)
        (u₁ := 1 / 2 + 1 / (2 * (B : ℝ))) (w₁ := 1 / (2 * (B : ℝ)))
        (u₂ := 3 / 4) (w₂ := 3 / (2 * (B : ℝ)))
        (diamond_D10_le (by linarith) (by linarith) (by linarith) (by linarith))
        (diamond_D10_le (by norm_num) (by norm_num) (by positivity) (by linarith))
        ?_ ?_ (by push_cast; norm_num) (by push_cast; norm_num) ?_ ?_ ?_ ?_ ?_
      · push_cast; have : (0 : ℝ) < 1 / (2 * (B : ℝ)) := by positivity
        linarith
      · push_cast; linarith
      · push_cast
        have : ((B : ℝ) / 2) * (1 / (2 * (B : ℝ))) = 1 / 4 := by
          field_simp [show (B : ℝ) ≠ 0 by linarith]; ring
        linarith
      · push_cast
        have : ((B : ℝ) / 2) * (1 / (2 * (B : ℝ))) = 1 / 4 := by
          field_simp [show (B : ℝ) ≠ 0 by linarith]; ring
        linarith
      · push_cast
        have : ((B : ℝ) / 2) * (3 / (2 * (B : ℝ))) = 3 / 4 := by
          field_simp [show (B : ℝ) ≠ 0 by linarith]; ring
        linarith
      · push_cast
        have : ((B : ℝ) / 2) * (3 / (2 * (B : ℝ))) = 3 / 4 := by
          field_simp [show (B : ℝ) ≠ 0 by linarith]; ring
        linarith
      · push_cast
        have hdiff : ((((Cu : ℝ) / 2) * (3 / 4) + ((Cw : ℝ) / 2) * (3 / (2 * (B : ℝ)))) -
            (((Cu : ℝ) / 2) * (1 / 2 + 1 / (2 * (B : ℝ))) + ((Cw : ℝ) / 2) * (1 / (2 * (B : ℝ))))) =
            ((Cu : ℝ) * ((B : ℝ) - 2) + 4 * (Cw : ℝ)) / (8 * (B : ℝ)) := by
          field_simp [show (B : ℝ) ≠ 0 by linarith]; ring
        rw [hdiff]
        have hnum_ge : 4 * (B : ℝ) ≤ (Cu : ℝ) * ((B : ℝ) - 2) + 4 * (Cw : ℝ) := by
          rcases hdiag with h5 | ⟨rfl, h2⟩
          · have : (5 : ℝ) ≤ (Cu : ℝ) := by exact_mod_cast h5
            nlinarith
          · push_cast; have : (2 : ℝ) ≤ (Cw : ℝ) := by exact_mod_cast h2
            linarith
        rw [abs_of_nonneg (div_nonneg (by linarith) (by linarith)),
          div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    · by_cases h41 : Cu = 4 ∧ Cw = 1
      · -- `(Cu, Cw) = (4, 1)`: point `(-3 / 8, 1 - 1 / (2B))` in `D_{0, 1}`:
        left
        rcases h41 with ⟨rfl, rfl⟩
        have hd : |(-3 / 8 : ℝ) - ((0 : ℤ) : ℝ)| + |(1 - 1 / (2 * (B : ℝ))) - ((1 : ℤ) : ℝ)| ≤ 1 / 2 := by
          push_cast; rw [sub_zero]
          have h1 : |(-3 / 8 : ℝ)| = 3 / 8 := by norm_num
          have h2 : (1 - 1 / (2 * (B : ℝ))) - 1 = -(1 / (2 * (B : ℝ))) := by ring
          rw [h1, h2, abs_neg, abs_of_pos (by positivity)]; linarith
        rcases distInt_diamond_coords (k₁ := 0) (k₂ := 1) (by decide) hd with ⟨hf0, hf1⟩
        refine ⟨-3 / 8, 1 - 1 / (2 * (B : ℝ)), fun i ↦ ?_⟩
        fin_cases i
        · exact hf0
        · exact hf1
        · dsimp [fiveFormVec]; push_cast
          have : ((2 : ℝ) / 2) * (-3 / 8) = -(3 / 8 : ℝ) := by ring
          rw [this, distInt_neg]; exact quarter_le_distInt_of_mem_Icc (by norm_num) (by norm_num)
        · dsimp [fiveFormVec]; push_cast
          have : ((B : ℝ) / 2) * (1 - 1 / (2 * (B : ℝ))) =
              ((2 * B - 1 : ℤ) : ℝ) / ((4 : ℤ) : ℝ) := by
            push_cast; field_simp [show (B : ℝ) ≠ 0 by linarith]; ring
          rw [this]; exact quarter_le_distInt_div_of_emod (by norm_num) (by omega) (by omega)
        · dsimp [fiveFormVec]; push_cast
          have : ((4 : ℝ) / 2) * (-3 / 8) + ((1 : ℝ) / 2) * (1 - 1 / (2 * (B : ℝ))) =
              (3 / 4 - 1 / (4 * (B : ℝ))) - ((1 : ℤ) : ℝ) := by push_cast; ring
          rw [this, distInt_sub_int]
          have : 0 < 1 / (4 * (B : ℝ)) := by positivity
          exact quarter_le_distInt_of_mem_Icc (by linarith) (by linarith)
      · by_cases hCu3 : Cu = 3
        · subst hCu3
          by_cases hCw1 : Cw = 1
          · subst hCw1
            by_cases hB8 : B % 8 = 0
            · -- `A = 2, B = 8m, Cu = 3, Cw = 1` => Exceptional Family F3b!
              right
              obtain ⟨m, rfl⟩ : ∃ m : ℤ, B = 8 * m := ⟨B / 8, by omega⟩
              have hm1 : 1 ≤ m := by omega
              have hα : ((2 : ℚ) / 2) = 1 := by norm_num
              have hβ : (((8 * m : ℤ) : ℚ) / 2) = 4 * (m : ℚ) := by push_cast; ring
              have hcu : ((3 : ℚ) / 2) = 3 / 2 := rfl
              have hcw : ((1 : ℚ) / 2) = 1 / 2 := rfl
              rw [hα, hβ]
              exact fiveForm_b2Ext_F3b hm1
            · -- `8 ∤ B`: `(1/4, 3/4)` (`(3B) % 8 ∈ [2, 6]`) or `(3/4, 1/4)` (`B % 8 ∈ [2, 6]`):
              left
              have hmod : (2 ≤ (3 * B) % 8 ∧ (3 * B) % 8 ≤ 6) ∨ (2 ≤ B % 8 ∧ B % 8 ≤ 6) := by omega
              rcases hmod with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
              · refine ⟨1 / 4, 3 / 4, fun i ↦ ?_⟩
                fin_cases i
                · dsimp [fiveFormVec]; norm_num
                  exact quarter_le_distInt_of_mem_Icc (by norm_num) (by norm_num)
                · dsimp [fiveFormVec]; norm_num
                  exact quarter_le_distInt_of_mem_Icc (by norm_num) (by norm_num)
                · dsimp [fiveFormVec]; push_cast
                  have : ((2 : ℝ) / 2) * (1 / 4) = 1 / 4 := by ring
                  rw [this]; exact quarter_le_distInt_of_mem_Icc (by norm_num) (by norm_num)
                · dsimp [fiveFormVec]; push_cast
                  have : ((B : ℝ) / 2) * (3 / 4) = ((3 * B : ℤ) : ℝ) / ((8 : ℤ) : ℝ) := by
                    push_cast; ring
                  rw [this]; exact quarter_le_distInt_div_of_emod (by norm_num) (by omega) (by omega)
                · dsimp [fiveFormVec]; push_cast
                  have : ((3 : ℝ) / 2) * (1 / 4) + ((1 : ℝ) / 2) * (3 / 4) = 3 / 4 := by ring
                  rw [this]; exact quarter_le_distInt_of_mem_Icc (by norm_num) (by norm_num)
              · refine ⟨3 / 4, 1 / 4, fun i ↦ ?_⟩
                fin_cases i
                · dsimp [fiveFormVec]
                  have : ((1 / 4 : ℝ) - 3 / 4) / 2 = -(1 / 4 : ℝ) := by ring
                  rw [this, distInt_neg]; exact quarter_le_distInt_of_mem_Icc (by norm_num) (by norm_num)
                · dsimp [fiveFormVec]; norm_num
                  exact quarter_le_distInt_of_mem_Icc (by norm_num) (by norm_num)
                · dsimp [fiveFormVec]; push_cast
                  have : ((2 : ℝ) / 2) * (3 / 4) = 3 / 4 := by ring
                  rw [this]; exact quarter_le_distInt_of_mem_Icc (by norm_num) (by norm_num)
                · dsimp [fiveFormVec]; push_cast
                  have : ((B : ℝ) / 2) * (1 / 4) = (B : ℝ) / ((8 : ℤ) : ℝ) := by push_cast; ring
                  rw [this]; exact quarter_le_distInt_div_of_emod (by norm_num) (by omega) (by omega)
                · dsimp [fiveFormVec]; push_cast
                  have : ((3 : ℝ) / 2) * (3 / 4) + ((1 : ℝ) / 2) * (1 / 4) =
                      (1 / 4 : ℝ) + ((1 : ℤ) : ℝ) := by push_cast; ring
                  rw [this, distInt_add_int]
                  exact quarter_le_distInt_of_mem_Icc (by norm_num) (by norm_num)
          · -- `Cu = 3, 2 ≤ Cw < B`:
            left
            by_cases hCw_odd : Cw % 2 = 1
            · -- `Cw = 2k + 1 ≥ 3`: `(-1/2 + 1/(2B), 1 - 1/(2B))` in `D_{0, 1}`:
              obtain ⟨k, rfl⟩ : ∃ k : ℤ, Cw = 2 * k + 1 := ⟨Cw / 2, by omega⟩
              have hk1 : 1 ≤ k := by omega
              have hd : |(-1 / 2 + 1 / (2 * (B : ℝ))) - ((0 : ℤ) : ℝ)| +
                  |(1 - 1 / (2 * (B : ℝ))) - ((1 : ℤ) : ℝ)| ≤ 1 / 2 := by
                push_cast; rw [sub_zero]
                have h1 : -1 / 2 + 1 / (2 * (B : ℝ)) = -(1 / 2 - 1 / (2 * (B : ℝ))) := by ring
                have h2 : (1 - 1 / (2 * (B : ℝ))) - 1 = -(1 / (2 * (B : ℝ))) := by ring
                rw [h1, h2, abs_neg, abs_neg, abs_of_nonneg (by linarith), abs_of_pos (by positivity)]
                linarith
              rcases distInt_diamond_coords (k₁ := 0) (k₂ := 1) (by decide) hd with ⟨hf0, hf1⟩
              refine ⟨-1 / 2 + 1 / (2 * (B : ℝ)), 1 - 1 / (2 * (B : ℝ)), fun i ↦ ?_⟩
              fin_cases i
              · exact hf0
              · exact hf1
              · dsimp [fiveFormVec]; push_cast
                have : ((2 : ℝ) / 2) * (-1 / 2 + 1 / (2 * (B : ℝ))) =
                    (1 / 2 + 1 / (2 * (B : ℝ))) - ((1 : ℤ) : ℝ) := by push_cast; ring
                rw [this, distInt_sub_int]
                have : (0 : ℝ) < 1 / (2 * (B : ℝ)) := by positivity
                exact quarter_le_distInt_of_mem_Icc (by linarith) (by linarith)
              · dsimp [fiveFormVec]; push_cast
                have : ((B : ℝ) / 2) * (1 - 1 / (2 * (B : ℝ))) =
                    ((2 * B - 1 : ℤ) : ℝ) / ((4 : ℤ) : ℝ) := by
                  push_cast; field_simp [show (B : ℝ) ≠ 0 by linarith]; ring
                rw [this]; exact quarter_le_distInt_div_of_emod (by norm_num) (by omega) (by omega)
              · dsimp [fiveFormVec]; push_cast
                have hdiff_bound : -1 / 4 < (3 - (2 * (k : ℝ) + 1)) / (4 * (B : ℝ)) ∧
                    (3 - (2 * (k : ℝ) + 1)) / (4 * (B : ℝ)) ≤ 0 := by
                  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
                  have hkcw : 2 * (k : ℝ) + 1 < (B : ℝ) := by push_cast at hCw_lt_BR; exact hCw_lt_BR
                  refine ⟨?_, div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)⟩
                  rw [lt_div_iff₀ (by linarith)]; linarith
                have heq : ((3 : ℝ) / 2) * (-1 / 2 + 1 / (2 * (B : ℝ))) +
                    ((2 * (k : ℝ) + 1) / 2) * (1 - 1 / (2 * (B : ℝ))) =
                    (3 / 4 + (3 - (2 * (k : ℝ) + 1)) / (4 * (B : ℝ))) + ((k - 1 : ℤ) : ℝ) := by
                  push_cast; field_simp [show (B : ℝ) ≠ 0 by linarith]; ring
                rw [heq, distInt_add_int]
                exact quarter_le_distInt_of_mem_Icc (by linarith) (by linarith)
            · -- `Cw = 2k ≥ 2` even: `(1/2 - 1/(2B), 1 - 1/(2B))` in `D_{0, 1}`:
              obtain ⟨k, rfl⟩ : ∃ k : ℤ, Cw = 2 * k := ⟨Cw / 2, by omega⟩
              have hd : |(1 / 2 - 1 / (2 * (B : ℝ))) - ((0 : ℤ) : ℝ)| +
                  |(1 - 1 / (2 * (B : ℝ))) - ((1 : ℤ) : ℝ)| ≤ 1 / 2 := by
                push_cast; rw [sub_zero, abs_of_nonneg (by linarith)]
                have : (1 - 1 / (2 * (B : ℝ))) - 1 = -(1 / (2 * (B : ℝ))) := by ring
                rw [this, abs_neg, abs_of_pos (by positivity)]; linarith
              rcases distInt_diamond_coords (k₁ := 0) (k₂ := 1) (by decide) hd with ⟨hf0, hf1⟩
              refine ⟨1 / 2 - 1 / (2 * (B : ℝ)), 1 - 1 / (2 * (B : ℝ)), fun i ↦ ?_⟩
              fin_cases i
              · exact hf0
              · exact hf1
              · dsimp [fiveFormVec]; push_cast
                have : ((2 : ℝ) / 2) * (1 / 2 - 1 / (2 * (B : ℝ))) = 1 / 2 - 1 / (2 * (B : ℝ)) := by ring
                rw [this]
                have : (0 : ℝ) < 1 / (2 * (B : ℝ)) := by positivity
                exact quarter_le_distInt_of_mem_Icc (by linarith) (by linarith)
              · dsimp [fiveFormVec]; push_cast
                have : ((B : ℝ) / 2) * (1 - 1 / (2 * (B : ℝ))) =
                    ((2 * B - 1 : ℤ) : ℝ) / ((4 : ℤ) : ℝ) := by
                  push_cast; field_simp [show (B : ℝ) ≠ 0 by linarith]; ring
                rw [this]; exact quarter_le_distInt_div_of_emod (by norm_num) (by omega) (by omega)
              · dsimp [fiveFormVec]; push_cast
                have hbound : 0 < (3 + 2 * (k : ℝ)) / (4 * (B : ℝ)) ∧
                    (3 + 2 * (k : ℝ)) / (4 * (B : ℝ)) ≤ 1 / 2 := by
                  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
                  have hkcw : 2 * (k : ℝ) ≤ (B : ℝ) - 1 := by exact_mod_cast (by omega : 2 * k ≤ B - 1)
                  refine ⟨by positivity, ?_⟩
                  rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
                have heq : ((3 : ℝ) / 2) * (1 / 2 - 1 / (2 * (B : ℝ))) +
                    ((2 * (k : ℝ)) / 2) * (1 - 1 / (2 * (B : ℝ))) =
                    (3 / 4 - (3 + 2 * (k : ℝ)) / (4 * (B : ℝ))) + (k : ℝ) := by
                  field_simp [show (B : ℝ) ≠ 0 by linarith]; ring
                rw [heq, distInt_add_int]
                exact quarter_le_distInt_of_mem_Icc (by linarith) (by linarith)
        · -- Now `Cu ∈ {1, 2}` and `1 ≤ Cw < B`:
          left
          have hCu_le2 : Cu = 1 ∨ Cu = 2 := by omega
          by_cases hCw_odd : Cw % 2 = 1
          · -- `Cw = 2k + 1` odd, `Cu ∈ {1, 2}`: `(1 / 4, 1 - 1 / (2B))` in `D_{0, 1}`:
            obtain ⟨k, rfl⟩ : ∃ k : ℤ, Cw = 2 * k + 1 := ⟨Cw / 2, by omega⟩
            have hd : |(1 / 4 : ℝ) - ((0 : ℤ) : ℝ)| + |(1 - 1 / (2 * (B : ℝ))) - ((1 : ℤ) : ℝ)| ≤ 1 / 2 := by
              push_cast; rw [sub_zero, abs_of_pos (by norm_num)]
              have : (1 - 1 / (2 * (B : ℝ))) - 1 = -(1 / (2 * (B : ℝ))) := by ring
              rw [this, abs_neg, abs_of_pos (by positivity)]; linarith
            rcases distInt_diamond_coords (k₁ := 0) (k₂ := 1) (by decide) hd with ⟨hf0, hf1⟩
            refine ⟨1 / 4, 1 - 1 / (2 * (B : ℝ)), fun i ↦ ?_⟩
            fin_cases i
            · exact hf0
            · exact hf1
            · dsimp [fiveFormVec]; push_cast
              have : ((2 : ℝ) / 2) * (1 / 4) = 1 / 4 := by ring
              rw [this]; exact quarter_le_distInt_of_mem_Icc (by norm_num) (by norm_num)
            · dsimp [fiveFormVec]; push_cast
              have : ((B : ℝ) / 2) * (1 - 1 / (2 * (B : ℝ))) =
                  ((2 * B - 1 : ℤ) : ℝ) / ((4 : ℤ) : ℝ) := by
                push_cast; field_simp [show (B : ℝ) ≠ 0 by linarith]; ring
              rw [this]; exact quarter_le_distInt_div_of_emod (by norm_num) (by omega) (by omega)
            · dsimp [fiveFormVec]; push_cast
              have hcw_bound : 0 < (2 * (k : ℝ) + 1) / (4 * (B : ℝ)) ∧
                  (2 * (k : ℝ) + 1) / (4 * (B : ℝ)) < 1 / 4 := by
                have hk0 : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 0 ≤ k)
                have hltB : 2 * (k : ℝ) + 1 < (B : ℝ) := by push_cast at hCw_lt_BR; exact hCw_lt_BR
                refine ⟨by positivity, ?_⟩
                rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
              have hCu_bound : 1 / 8 ≤ (Cu : ℝ) / 8 ∧ (Cu : ℝ) / 8 ≤ 1 / 4 := by
                rcases hCu_le2 with rfl | rfl <;> (push_cast; norm_num)
              have heq : ((Cu : ℝ) / 2) * (1 / 4) +
                  ((2 * (k : ℝ) + 1) / 2) * (1 - 1 / (2 * (B : ℝ))) =
                  (1 / 2 + (Cu : ℝ) / 8 - (2 * (k : ℝ) + 1) / (4 * (B : ℝ))) + (k : ℝ) := by
                field_simp [show (B : ℝ) ≠ 0 by linarith]; ring
              rw [heq, distInt_add_int]
              exact quarter_le_distInt_of_mem_Icc (by linarith) (by linarith)
          · -- `Cw` is even (`2 ≤ Cw < B`):
            rcases hCu_le2 with rfl | rfl
            · -- `Cu = 1, Cw < B`: `(3 / 4, 1 / (2B))` in `D_{1, 0}`:
              have hd : |(3 / 4 : ℝ) - ((1 : ℤ) : ℝ)| + |1 / (2 * (B : ℝ)) - ((0 : ℤ) : ℝ)| ≤ 1 / 2 :=
                diamond_D10_le (by norm_num) (by norm_num) (by positivity) (by linarith)
              rcases distInt_diamond_coords (k₁ := 1) (k₂ := 0) (by decide) hd with ⟨hf0, hf1⟩
              refine ⟨3 / 4, 1 / (2 * (B : ℝ)), fun i ↦ ?_⟩
              fin_cases i
              · exact hf0
              · exact hf1
              · dsimp [fiveFormVec]; push_cast
                have : ((2 : ℝ) / 2) * (3 / 4) = 3 / 4 := by ring
                rw [this]; exact quarter_le_distInt_of_mem_Icc (by norm_num) (by norm_num)
              · dsimp [fiveFormVec]; push_cast
                have : ((B : ℝ) / 2) * (1 / (2 * (B : ℝ))) = 1 / 4 := by
                  field_simp [show (B : ℝ) ≠ 0 by linarith]; ring
                rw [this]; exact quarter_le_distInt_of_mem_Icc (by norm_num) (by norm_num)
              · dsimp [fiveFormVec]; push_cast
                have hcw_bound : 0 < (Cw : ℝ) / (4 * (B : ℝ)) ∧ (Cw : ℝ) / (4 * (B : ℝ)) < 1 / 4 := by
                  refine ⟨by positivity, ?_⟩
                  rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
                have : ((1 : ℝ) / 2) * (3 / 4) + ((Cw : ℝ) / 2) * (1 / (2 * (B : ℝ))) =
                    3 / 8 + (Cw : ℝ) / (4 * (B : ℝ)) := by
                  field_simp [show (B : ℝ) ≠ 0 by linarith]; ring
                rw [this]; exact quarter_le_distInt_of_mem_Icc (by linarith) (by linarith)
            · -- `Cu = 2, Cw = 2q` (`1 ≤ q`, `2q < B`):
              obtain ⟨q, rfl⟩ : ∃ q : ℤ, Cw = 2 * q := ⟨Cw / 2, by omega⟩
              by_cases hq1 : q = 1
              · -- `(Cu, Cw) = (2, 2)`: `fiveForm_w_interval_D01` at `u = -1/4, w ∈ [3/4, 1]`:
                subst hq1
                exact fiveForm_w_interval_D01 (A := 2) (B := B) (Cu := 2) (Cw := 2 * 1) (nf4 := 0)
                  (u := -1 / 4) (wa := 3 / 4) (wb := 1) (by omega) (by norm_num)
                  (by norm_num) (by norm_num)
                  (by
                    push_cast
                    have : ((2 : ℝ) / 2) * (-1 / 4) = -(1 / 4 : ℝ) := by ring
                    rw [this, distInt_neg]
                    exact quarter_le_distInt_of_mem_Icc (by norm_num) (by norm_num))
                  (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num)
                  (by linarith)
              · by_cases hq2 : q = 2
                · -- `(Cu, Cw) = (2, 4)`: `fiveForm_w_interval_D01` at `u = -1/4, w ∈ [3/4, 1], nf4 = 1`:
                  subst hq2
                  exact fiveForm_w_interval_D01 (A := 2) (B := B) (Cu := 2) (Cw := 2 * 2) (nf4 := 1)
                    (u := -1 / 4) (wa := 3 / 4) (wb := 1) (by omega) (by norm_num)
                    (by norm_num) (by norm_num)
                    (by
                      push_cast
                      have : ((2 : ℝ) / 2) * (-1 / 4) = -(1 / 4 : ℝ) := by ring
                      rw [this, distInt_neg]
                      exact quarter_le_distInt_of_mem_Icc (by norm_num) (by norm_num))
                    (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num)
                    (by linarith)
                · -- `q ≥ 3`: `fiveForm_caseC_even_pair` (`1/4 + 1/(2q) + 1/(2B) ≤ 1/4 + 1/6 + 1/12 = 1/2`):
                  have hq3 : 3 ≤ q := by omega
                  have hq3R : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
                  have h12q_le : 1 / (2 * (q : ℝ)) ≤ 1 / 6 := by
                    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
                  simpa using fiveForm_caseC_even_pair (A := 2) (B := B) (p := 1) (q := q)
                    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                    (by push_cast; linarith)

/-- **Subcase `3 ≤ A ≤ B, B ≥ 6`**: always achieves `≥ 1 / 4`. -/
private lemma fiveForm_caseC_Age3_Bge6 {A B Cu Cw : ℤ}
    (hA : 3 ≤ A) (hAB : A ≤ B) (hB : 6 ≤ B) (hCu : 1 ≤ Cu) (hCw : 1 ≤ Cw) :
    ∃ u w : ℝ, ∀ i : Fin 5,
      1 / 4 ≤ distInt (fiveFormVec ((A : ℚ) / 2) ((B : ℚ) / 2) ((Cu : ℚ) / 2) ((Cw : ℚ) / 2) u w i) := by
  have hAR : (3 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hABR : (A : ℝ) ≤ (B : ℝ) := by exact_mod_cast hAB
  have hBR : (6 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hCuR : (1 : ℝ) ≤ (Cu : ℝ) := by exact_mod_cast hCu
  have hCwR : (1 : ℝ) ≤ (Cw : ℝ) := by exact_mod_cast hCw
  have h12A_le : 1 / (2 * (A : ℝ)) ≤ 1 / 6 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h12B_le : 1 / (2 * (B : ℝ)) ≤ 1 / 12 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h32B_le : 3 / (2 * (B : ℝ)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  by_cases hCu_gt : A < Cu
  · -- Horizontal segment in `D_{0, 1}` at `w₀ = 1 - 1/(2B)`:
    have hCuAR : (A : ℝ) + 1 ≤ (Cu : ℝ) := by exact_mod_cast (by omega : A + 1 ≤ Cu)
    let nw : ℤ := (B - 1) / 2
    have hnw_bounds : 2 * (nw : ℝ) + 1 ≤ (B : ℝ) ∧ (B : ℝ) ≤ 2 * (nw : ℝ) + 2 := by
      constructor <;> exact_mod_cast (by dsimp [nw]; omega)
    let w₀ : ℝ := 1 - 1 / (2 * (B : ℝ))
    let u₁ : ℝ := 1 / (2 * (A : ℝ))
    let u₂ : ℝ := min (3 / (2 * (A : ℝ))) (1 / 2 - 1 / (2 * (B : ℝ)))
    have hu₂_ge : u₁ ≤ u₂ :=
      le_min (by dsimp [u₁]; rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith)
        (by dsimp [u₁]; linarith)
    have hu₂_pos : 0 ≤ u₂ := by
      have : (0 : ℝ) < u₁ := by dsimp [u₁]; positivity
      linarith
    have hw₀_val : ((B : ℝ) / 2) * w₀ = (B : ℝ) / 2 - 1 / 4 := by
      dsimp [w₀]; field_simp [show (B : ℝ) ≠ 0 by linarith]; ring
    refine exists_witness_of_diamond_segment (k₁ := 0) (k₂ := 1) (nu := 0) (nw := nw) (by decide)
      (u₁ := u₁) (w₁ := w₀) (u₂ := u₂) (w₂ := w₀)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · push_cast; rw [sub_zero, abs_of_pos (by dsimp [u₁]; positivity)]
      have : w₀ - 1 = -(1 / (2 * (B : ℝ))) := by dsimp [w₀]; ring
      rw [this, abs_neg, abs_of_pos (by positivity)]; dsimp [u₁]; linarith
    · push_cast; rw [sub_zero, abs_of_nonneg hu₂_pos]
      have : w₀ - 1 = -(1 / (2 * (B : ℝ))) := by dsimp [w₀]; ring
      rw [this, abs_neg, abs_of_pos (by positivity)]
      have : u₂ ≤ 1 / 2 - 1 / (2 * (B : ℝ)) := min_le_right _ _
      linarith
    · push_cast; dsimp [u₁]
      have : ((A : ℝ) / 2) * (1 / (2 * (A : ℝ))) = 1 / 4 := by
        field_simp [show (A : ℝ) ≠ 0 by linarith]; ring
      linarith
    · push_cast; dsimp [u₁]
      have : ((A : ℝ) / 2) * (1 / (2 * (A : ℝ))) = 1 / 4 := by
        field_simp [show (A : ℝ) ≠ 0 by linarith]; ring
      linarith
    · push_cast
      have h1 : ((A : ℝ) / 2) * u₁ ≤ ((A : ℝ) / 2) * u₂ :=
        mul_le_mul_of_nonneg_left hu₂_ge (by linarith)
      have : ((A : ℝ) / 2) * u₁ = 1 / 4 := by
        dsimp [u₁]; field_simp [show (A : ℝ) ≠ 0 by linarith]; ring
      linarith
    · push_cast
      have h1 : ((A : ℝ) / 2) * u₂ ≤ ((A : ℝ) / 2) * (3 / (2 * (A : ℝ))) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
      have : ((A : ℝ) / 2) * (3 / (2 * (A : ℝ))) = 3 / 4 := by
        field_simp [show (A : ℝ) ≠ 0 by linarith]; ring
      linarith
    · push_cast; rw [hw₀_val]; linarith
    · push_cast; rw [hw₀_val]; linarith
    · push_cast; rw [hw₀_val]; linarith
    · push_cast; rw [hw₀_val]; linarith
    · push_cast
      have : ((((Cu : ℝ) / 2) * u₂ + ((Cw : ℝ) / 2) * w₀) -
          (((Cu : ℝ) / 2) * u₁ + ((Cw : ℝ) / 2) * w₀)) = ((Cu : ℝ) / 2) * (u₂ - u₁) := by ring
      rw [this, abs_of_nonneg (by nlinarith)]
      rcases min_choice (3 / (2 * (A : ℝ))) (1 / 2 - 1 / (2 * (B : ℝ))) with hmin | hmin
      · change u₂ = _ at hmin; rw [hmin]; dsimp [u₁]
        have : ((Cu : ℝ) / 2) * (3 / (2 * (A : ℝ)) - 1 / (2 * (A : ℝ))) =
            (Cu : ℝ) / (2 * (A : ℝ)) := by field_simp [show (A : ℝ) ≠ 0 by linarith]; ring
        rw [this, div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
      · change u₂ = _ at hmin; rw [hmin]; dsimp [u₁]
        have hdiff_ge : 1 / 4 ≤ (1 / 2 - 1 / (2 * (B : ℝ))) - 1 / (2 * (A : ℝ)) := by linarith
        nlinarith
  · by_cases hCw_gt : B < Cw
    · -- Vertical segment in `D_{1, 0}` at `u₀ = 1 - 1/(2A)`, `w ∈ [1/(2B), 3/(2B)]`:
      have hCwBR : (B : ℝ) + 1 ≤ (Cw : ℝ) := by exact_mod_cast (by omega : B + 1 ≤ Cw)
      let nu : ℤ := (A - 1) / 2
      have hnu_bounds : 2 * (nu : ℝ) + 1 ≤ (A : ℝ) ∧ (A : ℝ) ≤ 2 * (nu : ℝ) + 2 := by
        constructor <;> exact_mod_cast (by dsimp [nu]; omega)
      let u₀ : ℝ := 1 - 1 / (2 * (A : ℝ))
      have hu₀_val : ((A : ℝ) / 2) * u₀ = (A : ℝ) / 2 - 1 / 4 := by
        dsimp [u₀]; field_simp [show (A : ℝ) ≠ 0 by linarith]; ring
      have h12A_pos : (0 : ℝ) < 1 / (2 * (A : ℝ)) := by positivity
      refine exists_witness_of_diamond_segment (k₁ := 1) (k₂ := 0) (nu := nu) (nw := 0) (by decide)
        (u₁ := u₀) (w₁ := 1 / (2 * (B : ℝ))) (u₂ := u₀) (w₂ := 3 / (2 * (B : ℝ)))
        (diamond_D10_le (by dsimp [u₀]; linarith) (by dsimp [u₀]; linarith)
          (by positivity) (by dsimp [u₀]; linarith))
        (diamond_D10_le (by dsimp [u₀]; linarith) (by dsimp [u₀]; linarith)
          (by positivity) (by dsimp [u₀]; linarith))
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · push_cast; rw [hu₀_val]; linarith
      · push_cast; rw [hu₀_val]; linarith
      · push_cast; rw [hu₀_val]; linarith
      · push_cast; rw [hu₀_val]; linarith
      · push_cast
        have : ((B : ℝ) / 2) * (1 / (2 * (B : ℝ))) = 1 / 4 := by
          field_simp [show (B : ℝ) ≠ 0 by linarith]; ring
        linarith
      · push_cast
        have : ((B : ℝ) / 2) * (1 / (2 * (B : ℝ))) = 1 / 4 := by
          field_simp [show (B : ℝ) ≠ 0 by linarith]; ring
        linarith
      · push_cast
        have : ((B : ℝ) / 2) * (3 / (2 * (B : ℝ))) = 3 / 4 := by
          field_simp [show (B : ℝ) ≠ 0 by linarith]; ring
        linarith
      · push_cast
        have : ((B : ℝ) / 2) * (3 / (2 * (B : ℝ))) = 3 / 4 := by
          field_simp [show (B : ℝ) ≠ 0 by linarith]; ring
        linarith
      · push_cast
        have : ((((Cu : ℝ) / 2) * u₀ + ((Cw : ℝ) / 2) * (3 / (2 * (B : ℝ)))) -
            (((Cu : ℝ) / 2) * u₀ + ((Cw : ℝ) / 2) * (1 / (2 * (B : ℝ))))) =
            (Cw : ℝ) / (2 * (B : ℝ)) := by field_simp [show (B : ℝ) ≠ 0 by linarith]; ring
        rw [this, abs_of_pos (by positivity), div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    · -- Now `Cu ≤ A` and `Cw ≤ B`:
      have hCuA : Cu ≤ A := not_lt.mp hCu_gt
      have hCwB : Cw ≤ B := not_lt.mp hCw_gt
      have hCuAR : (Cu : ℝ) ≤ (A : ℝ) := by exact_mod_cast hCuA
      have hCwBR : (Cw : ℝ) ≤ (B : ℝ) := by exact_mod_cast hCwB
      by_cases hCw_odd : Cw % 2 = 1
      · -- `(1 / (2A), 1 - 1 / (2B))` in `D_{0, 1}`:
        obtain ⟨k, rfl⟩ : ∃ k : ℤ, Cw = 2 * k + 1 := ⟨Cw / 2, by omega⟩
        have hd : |1 / (2 * (A : ℝ)) - ((0 : ℤ) : ℝ)| +
            |(1 - 1 / (2 * (B : ℝ))) - ((1 : ℤ) : ℝ)| ≤ 1 / 2 := by
          push_cast; rw [sub_zero, abs_of_pos (by positivity)]
          have : (1 - 1 / (2 * (B : ℝ))) - 1 = -(1 / (2 * (B : ℝ))) := by ring
          rw [this, abs_neg, abs_of_pos (by positivity)]; linarith
        rcases distInt_diamond_coords (k₁ := 0) (k₂ := 1) (by decide) hd with ⟨hf0, hf1⟩
        refine ⟨1 / (2 * (A : ℝ)), 1 - 1 / (2 * (B : ℝ)), fun i ↦ ?_⟩
        fin_cases i
        · exact hf0
        · exact hf1
        · dsimp [fiveFormVec]; push_cast
          have : ((A : ℝ) / 2) * (1 / (2 * (A : ℝ))) = 1 / 4 := by
            field_simp [show (A : ℝ) ≠ 0 by linarith]; ring
          rw [this]; exact quarter_le_distInt_of_mem_Icc (by norm_num) (by norm_num)
        · dsimp [fiveFormVec]; push_cast
          have : ((B : ℝ) / 2) * (1 - 1 / (2 * (B : ℝ))) =
              ((2 * B - 1 : ℤ) : ℝ) / ((4 : ℤ) : ℝ) := by
            push_cast; field_simp [show (B : ℝ) ≠ 0 by linarith]; ring
          rw [this]; exact quarter_le_distInt_div_of_emod (by norm_num) (by omega) (by omega)
        · dsimp [fiveFormVec]; push_cast
          have h1 : 0 < (Cu : ℝ) / (4 * (A : ℝ)) ∧ (Cu : ℝ) / (4 * (A : ℝ)) ≤ 1 / 4 := by
            refine ⟨by positivity, ?_⟩
            rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
          have h2 : 0 < (2 * (k : ℝ) + 1) / (4 * (B : ℝ)) ∧
              (2 * (k : ℝ) + 1) / (4 * (B : ℝ)) ≤ 1 / 4 := by
            have hk0 : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 0 ≤ k)
            have hleB : 2 * (k : ℝ) + 1 ≤ (B : ℝ) := by push_cast at hCwBR; exact hCwBR
            refine ⟨by positivity, ?_⟩
            rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
          have heq : ((Cu : ℝ) / 2) * (1 / (2 * (A : ℝ))) +
              ((2 * (k : ℝ) + 1) / 2) * (1 - 1 / (2 * (B : ℝ))) =
              (1 / 2 + (Cu : ℝ) / (4 * (A : ℝ)) - (2 * (k : ℝ) + 1) / (4 * (B : ℝ))) + (k : ℝ) := by
            field_simp [show (A : ℝ) ≠ 0 by linarith, show (B : ℝ) ≠ 0 by linarith]; ring
          rw [heq, distInt_add_int]
          exact quarter_le_distInt_of_mem_Icc (by linarith) (by linarith)
      · by_cases hCu_odd : Cu % 2 = 1
        · -- `(1 - 1 / (2A), 1 / (2B))` in `D_{1, 0}`:
          obtain ⟨k, rfl⟩ : ∃ k : ℤ, Cu = 2 * k + 1 := ⟨Cu / 2, by omega⟩
          have h12A_pos : (0 : ℝ) < 1 / (2 * (A : ℝ)) := by positivity
          have hd : |(1 - 1 / (2 * (A : ℝ))) - ((1 : ℤ) : ℝ)| +
              |1 / (2 * (B : ℝ)) - ((0 : ℤ) : ℝ)| ≤ 1 / 2 :=
            diamond_D10_le (by linarith) (by linarith) (by positivity) (by linarith)
          rcases distInt_diamond_coords (k₁ := 1) (k₂ := 0) (by decide) hd with ⟨hf0, hf1⟩
          refine ⟨1 - 1 / (2 * (A : ℝ)), 1 / (2 * (B : ℝ)), fun i ↦ ?_⟩
          fin_cases i
          · exact hf0
          · exact hf1
          · dsimp [fiveFormVec]; push_cast
            have : ((A : ℝ) / 2) * (1 - 1 / (2 * (A : ℝ))) =
                ((2 * A - 1 : ℤ) : ℝ) / ((4 : ℤ) : ℝ) := by
              push_cast; field_simp [show (A : ℝ) ≠ 0 by linarith]; ring
            rw [this]; exact quarter_le_distInt_div_of_emod (by norm_num) (by omega) (by omega)
          · dsimp [fiveFormVec]; push_cast
            have : ((B : ℝ) / 2) * (1 / (2 * (B : ℝ))) = 1 / 4 := by
              field_simp [show (B : ℝ) ≠ 0 by linarith]; ring
            rw [this]; exact quarter_le_distInt_of_mem_Icc (by norm_num) (by norm_num)
          · dsimp [fiveFormVec]; push_cast
            have h1 : 0 < (2 * (k : ℝ) + 1) / (4 * (A : ℝ)) ∧
                (2 * (k : ℝ) + 1) / (4 * (A : ℝ)) ≤ 1 / 4 := by
              have hk0 : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 0 ≤ k)
              have hleA : 2 * (k : ℝ) + 1 ≤ (A : ℝ) := by push_cast at hCuAR; exact hCuAR
              refine ⟨by positivity, ?_⟩
              rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
            have h2 : 0 < (Cw : ℝ) / (4 * (B : ℝ)) ∧ (Cw : ℝ) / (4 * (B : ℝ)) ≤ 1 / 4 := by
              refine ⟨by positivity, ?_⟩
              rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
            have heq : ((2 * (k : ℝ) + 1) / 2) * (1 - 1 / (2 * (A : ℝ))) +
                ((Cw : ℝ) / 2) * (1 / (2 * (B : ℝ))) =
                (1 / 2 - (2 * (k : ℝ) + 1) / (4 * (A : ℝ)) + (Cw : ℝ) / (4 * (B : ℝ))) + (k : ℝ) := by
              field_simp [show (A : ℝ) ≠ 0 by linarith, show (B : ℝ) ≠ 0 by linarith]; ring
            rw [heq, distInt_add_int]
            exact quarter_le_distInt_of_mem_Icc (by linarith) (by linarith)
        · -- Both `Cu = 2p` and `Cw = 2q` are even (`1 ≤ p`, `1 ≤ q`):
          obtain ⟨p, rfl⟩ : ∃ p : ℤ, Cu = 2 * p := ⟨Cu / 2, by omega⟩
          obtain ⟨q, rfl⟩ : ∃ q : ℤ, Cw = 2 * q := ⟨Cw / 2, by omega⟩
          by_cases hq2 : 2 ≤ q
          · -- `q ≥ 2`: `1 / (2A) + 1 / (2q) + 1 / (2B) ≤ 1/6 + 1/4 + 1/12 = 1/2`:
            have hq2R : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
            have h12q_le : 1 / (2 * (q : ℝ)) ≤ 1 / 4 := by
              rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
            simpa using fiveForm_caseC_even_pair (A := A) (B := B) (p := p) (q := q)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by linarith)
          · have hq1 : q = 1 := by omega
            subst hq1
            by_cases hp1 : p = 1
            · -- `(Cu, Cw) = (2, 2)`: `fiveForm_w_interval_D01` at `u = -1/(2A), w ∈ [1/2 + 1/(2A), 3/4 + 1/(2A)]`:
              subst hp1
              exact fiveForm_w_interval_D01 (A := A) (B := B) (Cu := 2 * 1) (Cw := 2 * 1) (nf4 := 0)
                (u := -1 / (2 * (A : ℝ)))
                (wa := 1 / 2 + 1 / (2 * (A : ℝ)))
                (wb := 3 / 4 + 1 / (2 * (A : ℝ)))
                (by omega) (by linarith)
                (by
                  have h1 : |-1 / (2 * (A : ℝ))| = 1 / (2 * (A : ℝ)) := by
                    have : -1 / (2 * (A : ℝ)) = -(1 / (2 * (A : ℝ))) := by ring
                    rw [this, abs_neg, abs_of_pos (by positivity)]
                  have h2 : |(1 / 2 + 1 / (2 * (A : ℝ))) - 1| = 1 / 2 - 1 / (2 * (A : ℝ)) := by
                    have : (1 / 2 + 1 / (2 * (A : ℝ))) - 1 = -(1 / 2 - 1 / (2 * (A : ℝ))) := by ring
                    rw [this, abs_neg, abs_of_nonneg (by linarith)]
                  linarith)
                (by
                  have h1 : |-1 / (2 * (A : ℝ))| = 1 / (2 * (A : ℝ)) := by
                    have : -1 / (2 * (A : ℝ)) = -(1 / (2 * (A : ℝ))) := by ring
                    rw [this, abs_neg, abs_of_pos (by positivity)]
                  have h2 : |(3 / 4 + 1 / (2 * (A : ℝ))) - 1| = 1 / 4 - 1 / (2 * (A : ℝ)) := by
                    have : (3 / 4 + 1 / (2 * (A : ℝ))) - 1 = -(1 / 4 - 1 / (2 * (A : ℝ))) := by ring
                    rw [this, abs_neg, abs_of_nonneg (by linarith)]
                  linarith)
                (by
                  have : ((A : ℝ) / 2) * (-1 / (2 * (A : ℝ))) = -(1 / 4 : ℝ) := by
                    field_simp [show (A : ℝ) ≠ 0 by linarith]; ring
                  rw [this, distInt_neg]
                  exact quarter_le_distInt_of_mem_Icc (by norm_num) (by norm_num))
                (by push_cast; ring_nf; norm_num)
                (by push_cast; ring_nf; norm_num)
                (by push_cast; ring_nf; norm_num)
                (by linarith)
            · -- `Cw = 2, Cu = 2p ≥ 4` (`p ≥ 2`, so `A ≥ 4`): swap `(u, w)` and apply `fiveForm_caseC_even_pair`!
              have hp2 : 2 ≤ p := by omega
              have hA4 : 4 ≤ A := by omega
              have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
              have hA4R : (4 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA4
              have h12p_le : 1 / (2 * (p : ℝ)) ≤ 1 / 4 := by
                rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
              have h12A4_le : 1 / (2 * (A : ℝ)) ≤ 1 / 8 := by
                rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
              rcases fiveForm_caseC_even_pair (A := B) (B := A) (p := 1) (q := p)
                  (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                  (by linarith) with ⟨w', u', hwu⟩
              refine ⟨u', w', fun i ↦ ?_⟩
              fin_cases i
              · have h0 := hwu 0
                dsimp [fiveFormVec] at h0 ⊢
                have : (w' - u') / 2 = -((u' - w') / 2) := by ring
                rwa [this, distInt_neg]
              · have h1 := hwu 1
                dsimp [fiveFormVec] at h1 ⊢
                have : (w' + u') / 2 = (u' + w') / 2 := by ring
                rwa [this]
              · exact hwu 3
              · exact hwu 2
              · have h4 := hwu 4
                dsimp [fiveFormVec] at h4 ⊢
                have heq : ((((2 * p : ℤ) : ℚ) / 2 : ℚ) : ℝ) * u' +
                    ((((2 * 1 : ℤ) : ℚ) / 2 : ℚ) : ℝ) * w' =
                    ((((2 * 1 : ℤ) : ℚ) / 2 : ℚ) : ℝ) * w' +
                    ((((2 * p : ℤ) : ℚ) / 2 : ℚ) : ℝ) * u' := by push_cast; ring
                have h4' : 1 / 4 ≤ distInt (((((2 * 1 : ℤ) : ℚ) / 2 : ℚ) : ℝ) * w' +
                    ((((2 * p : ℤ) : ℚ) / 2 : ℚ) : ℝ) * u') := h4
                change 1 / 4 ≤ distInt (((((2 * p : ℤ) : ℚ) / 2 : ℚ) : ℝ) * u' +
                    ((((2 * 1 : ℤ) : ℚ) / 2 : ℚ) : ℝ) * w')
                rwa [heq]

/-- Ordered positive integer lattice dichotomy (`1 ≤ A ≤ B`, `1 ≤ Cu`, `1 ≤ Cw`). -/
private lemma fiveForm_caseC_int_pos_le {A B Cu Cw : ℤ}
    (hA : 1 ≤ A) (hAB : A ≤ B) (hCu : 1 ≤ Cu) (hCw : 1 ≤ Cw) :
    FiveFormDichotomy ((A : ℚ) / 2) ((B : ℚ) / 2) ((Cu : ℚ) / 2) ((Cw : ℚ) / 2) := by
  by_cases hA1 : A = 1
  · subst hA1
    by_cases hB1 : B = 1
    · subst hB1; simpa using fiveForm_caseC_A1_B1 hCu hCw
    · exact Or.inl (fiveForm_caseC_A1_Bge2 (by omega) hCu hCw)
  · by_cases h22 : A = 2 ∧ B = 2
    · rcases h22 with ⟨rfl, rfl⟩; exact fiveForm_caseC_A2_B2 hCu hCw
    · by_cases hB5 : B ≤ 5
      · by_cases hsmall : Cu ≤ 10 ∧ Cw ≤ 10
        · exact Or.inl (fiveForm_caseC_box_small (by omega) hAB hB5 h22 hCu hsmall.1 hCw hsmall.2)
        · exact Or.inl (fiveForm_caseC_box_large (by omega) hAB hB5 h22 hCu hCw (by omega))
      · by_cases hA2 : A = 2
        · subst hA2; exact fiveForm_caseC_A2_Bge6 (by omega) hCu hCw
        · exact Or.inl (fiveForm_caseC_Age3_Bge6 (by omega) hAB (by omega) hCu hCw)

private lemma fiveForm_caseC_int_le {A B Cu Cw : ℤ}
    (hA : 1 ≤ A) (hAB : A ≤ B) (hCu : Cu ≠ 0) (hCw : Cw ≠ 0) :
    FiveFormDichotomy ((A : ℚ) / 2) ((B : ℚ) / 2) ((Cu : ℚ) / 2) ((Cw : ℚ) / 2) := by
  have hneg : ∀ x : ℤ, -((x : ℚ) / 2) = (((-x : ℤ) : ℚ) / 2) := fun x ↦ by push_cast; ring
  rcases lt_or_gt_of_ne hCu with hCu_lt | hCu_gt
  · apply fiveFormDichotomy_of_neg_u; rw [hneg Cu]
    rcases lt_or_gt_of_ne hCw with hCw_lt | hCw_gt
    · apply fiveFormDichotomy_of_neg_w; rw [hneg Cw]
      exact fiveForm_caseC_int_pos_le hA hAB (by omega) (by omega)
    · exact fiveForm_caseC_int_pos_le hA hAB (by omega) (by omega)
  · rcases lt_or_gt_of_ne hCw with hCw_lt | hCw_gt
    · apply fiveFormDichotomy_of_neg_w; rw [hneg Cw]
      exact fiveForm_caseC_int_pos_le hA hAB (by omega) (by omega)
    · exact fiveForm_caseC_int_pos_le hA hAB (by omega) (by omega)

/-- **Case C (`2 * α = A ≥ 1`, `2 * β = B ≥ 1`, `cu ≠ 0`, `cw ≠ 0`)**: five-form dichotomy. -/
lemma fiveFormDichotomy_caseC {A B : ℤ} {cu cw : ℚ}
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hcu : cu ≠ 0) (hcw : cw ≠ 0) :
    FiveFormDichotomy ((A : ℚ) / 2) ((B : ℚ) / 2) cu cw := by
  by_cases hCu_int : ∃ Cu : ℤ, 2 * cu = (Cu : ℚ)
  · by_cases hCw_int : ∃ Cw : ℤ, 2 * cw = (Cw : ℚ)
    · rcases hCu_int with ⟨Cu, hCu⟩
      rcases hCw_int with ⟨Cw, hCw⟩
      have hcu_eq : cu = (Cu : ℚ) / 2 := by linarith
      have hcw_eq : cw = (Cw : ℚ) / 2 := by linarith
      have hCu_nz : Cu ≠ 0 := by intro h0; apply hcu; rw [hcu_eq, h0]; norm_num
      have hCw_nz : Cw ≠ 0 := by intro h0; apply hcw; rw [hcw_eq, h0]; norm_num
      rw [hcu_eq, hcw_eq]
      rcases le_total A B with hAB | hBA
      · exact fiveForm_caseC_int_le hA hAB hCu_nz hCw_nz
      · apply fiveFormDichotomy_of_swap
        exact fiveForm_caseC_int_le hB hBA hCw_nz hCu_nz
    · apply fiveFormDichotomy_of_swap
      exact Or.inl (fiveForm_caseC_nonhalf_cu hB hA hCw_int)
  · exact Or.inl (fiveForm_caseC_nonhalf_cu hA hB hCu_int)

/-- **Master Five-Form Dichotomy Theorem**: for any nonzero `α, β ∈ ℚ \ {0}` and any
`(cu, cw) ≠ (0, 0)`, either some `(u, w) ∈ ℝ^2` gives all five forms torus distance `≥ 1 / 4`, or
`fiveFormSubtorus α β cu cw` is a signed coordinate permutation of `b2ExtSubtorus a b` for some
`(a, b) ≠ (0, 0)`. -/
theorem fiveFormDichotomy_all {α β cu cw : ℚ}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hnz : cu ≠ 0 ∨ cw ≠ 0) :
    FiveFormDichotomy α β cu cw := by
  -- First reduce to `0 < α` and `0 < β` via coordinate negation on index `2` or `3`:
  have hpos_all : ∀ {α' β' : ℚ}, 0 < α' → 0 < β' → FiveFormDichotomy α' β' cu cw := by
    intro α' β' hα' hβ'
    by_cases hzero : cu = 0 ∨ cw = 0
    · exact fiveFormDichotomy_of_zero_coeff hα' hβ' hnz hzero
    · have hcu : cu ≠ 0 := fun h ↦ hzero (Or.inl h)
      have hcw : cw ≠ 0 := fun h ↦ hzero (Or.inr h)
      by_cases hA : ∃ A : ℤ, 2 * α' = (A : ℚ)
      · by_cases hB : ∃ B : ℤ, 2 * β' = (B : ℚ)
        · rcases hA with ⟨A, hA_eq⟩
          rcases hB with ⟨B, hB_eq⟩
          have hA_pos : 1 ≤ A := by
            have : (0 : ℚ) < (A : ℚ) := by linarith
            have : 0 < A := by exact_mod_cast this
            omega
          have hB_pos : 1 ≤ B := by
            have : (0 : ℚ) < (B : ℚ) := by linarith
            have : 0 < B := by exact_mod_cast this
            omega
          have hα'_eq : α' = (A : ℚ) / 2 := by linarith
          have hβ'_eq : β' = (B : ℚ) / 2 := by linarith
          rw [hα'_eq, hβ'_eq]
          exact fiveFormDichotomy_caseC hA_pos hB_pos hcu hcw
        · exact fiveFormDichotomy_caseB hα' hβ' hcu hcw (Or.inr hB)
      · exact fiveFormDichotomy_caseB hα' hβ' hcu hcw (Or.inl hA)
  -- Helper: negating `α` preserves `FiveFormDichotomy` via `ε = ![1, 1, -1, 1, 1]`:
  have hneg_α : ∀ {α' β' : ℚ}, FiveFormDichotomy (-α') β' cu cw → FiveFormDichotomy α' β' cu cw := by
    intro α' β' h
    rcases h with ⟨u, w, huw⟩ | ⟨a, b, hab, hperm⟩
    · left
      refine ⟨u, w, fun i ↦ ?_⟩
      fin_cases i
      · exact huw 0
      · exact huw 1
      · have h2 := huw 2
        dsimp [fiveFormVec] at h2 ⊢
        have : ((-α' : ℚ) : ℝ) * u = -((α' : ℝ) * u) := by push_cast; ring
        rwa [this, distInt_neg] at h2
      · exact huw 3
      · exact huw 4
    · right
      let ε : Fin 5 → ℤ := ![1, 1, -1, 1, 1]
      have hε : ∀ i : Fin 5, ε i = 1 ∨ ε i = -1 := fun i ↦ by fin_cases i <;> decide
      have hp : IsSignedCoordPerm (fiveFormSubtorus α' β' cu cw) (fiveFormSubtorus (-α') β' cu cw) := by
        refine ⟨Equiv.refl _, ε, hε, ?_⟩
        ext x; simp only [Set.mem_ofPred, fiveFormSubtorus]
        constructor
        · rintro ⟨u, w, z, hxz⟩
          refine ⟨u, w, fun i ↦ ε i * z i, fun i ↦ ?_⟩
          dsimp [signedPermVec]; rw [hxz i]
          fin_cases i <;> (simp [ε, fiveFormVec]; try ring)
        · rintro ⟨u, w, z, hxz⟩
          refine ⟨u, w, fun i ↦ ε i * z i, fun i ↦ ?_⟩
          have hi := hxz i; dsimp [signedPermVec] at hi
          fin_cases i <;> (simp [ε, fiveFormVec] at hi ⊢; linarith)
      exact ⟨a, b, hab, isSignedCoordPerm_trans hp hperm⟩
  have hneg_β : ∀ {α' β' : ℚ}, FiveFormDichotomy α' (-β') cu cw → FiveFormDichotomy α' β' cu cw := by
    intro α' β' h
    rcases h with ⟨u, w, huw⟩ | ⟨a, b, hab, hperm⟩
    · left
      refine ⟨u, w, fun i ↦ ?_⟩
      fin_cases i
      · exact huw 0
      · exact huw 1
      · exact huw 2
      · have h3 := huw 3
        dsimp [fiveFormVec] at h3 ⊢
        have : ((-β' : ℚ) : ℝ) * w = -((β' : ℝ) * w) := by push_cast; ring
        rwa [this, distInt_neg] at h3
      · exact huw 4
    · right
      let ε : Fin 5 → ℤ := ![1, 1, 1, -1, 1]
      have hε : ∀ i : Fin 5, ε i = 1 ∨ ε i = -1 := fun i ↦ by fin_cases i <;> decide
      have hp : IsSignedCoordPerm (fiveFormSubtorus α' β' cu cw) (fiveFormSubtorus α' (-β') cu cw) := by
        refine ⟨Equiv.refl _, ε, hε, ?_⟩
        ext x; simp only [Set.mem_ofPred, fiveFormSubtorus]
        constructor
        · rintro ⟨u, w, z, hxz⟩
          refine ⟨u, w, fun i ↦ ε i * z i, fun i ↦ ?_⟩
          dsimp [signedPermVec]; rw [hxz i]
          fin_cases i <;> (simp [ε, fiveFormVec]; try ring)
        · rintro ⟨u, w, z, hxz⟩
          refine ⟨u, w, fun i ↦ ε i * z i, fun i ↦ ?_⟩
          have hi := hxz i; dsimp [signedPermVec] at hi
          fin_cases i <;> (simp [ε, fiveFormVec] at hi ⊢; linarith)
      exact ⟨a, b, hab, isSignedCoordPerm_trans hp hperm⟩
  rcases lt_or_gt_of_ne hα with hα_lt | hα_gt
  · apply hneg_α
    rcases lt_or_gt_of_ne hβ with hβ_lt | hβ_gt
    · apply hneg_β
      exact hpos_all (neg_pos.mpr hα_lt) (neg_pos.mpr hβ_lt)
    · exact hpos_all (neg_pos.mpr hα_lt) hβ_gt
  · rcases lt_or_gt_of_ne hβ with hβ_lt | hβ_gt
    · apply hneg_β
      exact hpos_all hα_gt (neg_pos.mpr hβ_lt)
    · exact hpos_all hα_gt hβ_gt

end TruthMines.LonelyRunnerCodimensionThree


