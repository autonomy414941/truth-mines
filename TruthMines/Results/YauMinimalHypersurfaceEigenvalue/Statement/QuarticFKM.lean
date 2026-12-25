module

public import TruthMines.Results.YauMinimalHypersurfaceEigenvalue.Statement.SecondEigenvalue

/-!
# Infinite Quartic (1, k) FKM Minimal Hypersurface Family and Clifford Quadratics
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.YauMinimalHypersurfaceEigenvalue

open scoped BigOperators

/-- Closed subset `V_2(ℝ^{k+2}) = {(e_1, e_2) ∈ ℝ^{k+2} × ℝ^{k+2} | ‖e_1‖² = 1 ∧ ‖e_2‖² = 1 ∧ ⟨e_1, e_2⟩ = 0}`. -/
def stiefelV2Set (k : ℕ) : Set ((Fin (k + 2) → ℝ) × (Fin (k + 2) → ℝ)) :=
  {p | vecNormSq p.1 = 1 ∧ vecNormSq p.2 = 1 ∧ vecDot p.1 p.2 = 0}

/-- Compact Stiefel manifold `V_2(ℝ^{k+2})` of orthonormal `2`-frames in `ℝ^{k+2}`. -/
abbrev StiefelV2 (k : ℕ) : Type := ↥(stiefelV2Set k)

lemma isOrthogonalMatrix_matMul {d : ℕ} {Q R : Fin d → Fin d → ℝ}
    (hQ : IsOrthogonalMatrix Q) (hR : IsOrthogonalMatrix R) :
    IsOrthogonalMatrix (matMul Q R) := fun y => by
  rw [matVecMul_mul, hQ, hR]

/-- Left `O(k + 2)` action on `StiefelV2 k`: `(e_1, e_2) ↦ (Q e_1, Q e_2)`. -/
def stiefelLeftAct {k : ℕ} (Q : Fin (k + 2) → Fin (k + 2) → ℝ)
    (hQ : IsOrthogonalMatrix Q) (p : StiefelV2 k) : StiefelV2 k :=
  ⟨(matVecMul Q p.1.1, matVecMul Q p.1.2),
   ⟨(hQ p.1.1).trans p.2.1, (hQ p.1.2).trans p.2.2.1,
    (isOrthogonalMatrix_vecDot hQ p.1.1 p.1.2).trans p.2.2.2⟩⟩

/-- Standard base 2-frame `(stdBasisVec 0, stdBasisVec 1) ∈ StiefelV2 k`. -/
def stiefelBaseFrame (k : ℕ) : StiefelV2 k :=
  ⟨(stdBasisVec 0, stdBasisVec 1),
   by
    have hb_norm : ∀ b : Fin (k + 2), vecNormSq (stdBasisVec b) = 1 := by
      intro b; unfold vecNormSq stdBasisVec
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b)]
      rw [Finset.sum_eq_zero (fun r hr => by simp [Finset.ne_of_mem_erase hr])]
      simp
    have h01 : (1 : Fin (k + 2)) ≠ 0 := by
      intro h; have := congrArg Fin.val h
      change 1 % (k + 2) = 0 at this
      rw [Nat.mod_eq_of_lt (by omega)] at this
      exact Nat.one_ne_zero this
    have hd : vecDot (stdBasisVec (0 : Fin (k + 2))) (stdBasisVec (1 : Fin (k + 2))) = 0 := by
      unfold vecDot stdBasisVec
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0)]
      rw [Finset.sum_eq_zero (fun r hr => by simp [Finset.ne_of_mem_erase hr])]
      simp [h01.symm]
    exact ⟨hb_norm 0, hb_norm 1, hd⟩⟩

/-- Polar angle extraction via `exists_circleParam_eq`: for any `(a, b) ∈ ℝ²`, there exists `θ ∈ ℝ`
such that `cos θ * a + sin θ * b = √(a² + b²)` and `-sin θ * a + cos θ * b = 0`. -/
lemma exists_polar_givens (a b : ℝ) :
    ∃ θ : ℝ,
      Real.cos θ * a + Real.sin θ * b = Real.sqrt (a ^ 2 + b ^ 2) ∧
      -Real.sin θ * a + Real.cos θ * b = 0 := by
  by_cases hab0 : a ^ 2 + b ^ 2 = 0
  · have ha : a = 0 := by nlinarith [sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a]
    refine ⟨0, ?_, ?_⟩ <;> simp [ha, hb]
  · have hpos : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hab0)
    let r := Real.sqrt (a ^ 2 + b ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have hr_sq : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (le_of_lt hpos)
    let u : UnitSphere 1 := ⟨![a / r, b / r], by
      unfold vecNormSq; rw [Fin.sum_univ_two]; dsimp
      field_simp [hr_ne]; linarith [hr_sq]⟩
    obtain ⟨θ, _, hθ⟩ := exists_circleParam_eq u
    have hc : Real.cos θ = a / r := congrFun (congrArg Subtype.val hθ) 0
    have hs : Real.sin θ = b / r := congrFun (congrArg Subtype.val hθ) 1
    refine ⟨θ, ?_, ?_⟩
    · rw [hc, hs]; field_simp [hr_ne]; linarith [hr_sq]
    · rw [hc, hs]; field_simp [hr_ne]; ring

/-- Continuous Givens homotopy Lemma: for any `i ≠ j` in `Fin (k + 2)` and any `θ : ℝ`,
every `p : StiefelV2 k` is joined inside `stiefelV2Set k` by a continuous `[0, 1]`-curve to
`stiefelLeftAct (givensMat i j θ) ... p`. -/
lemma continuous_givens_path_stiefelV2 {k : ℕ} {i j : Fin (k + 2)} (hij : i ≠ j)
    (θ : ℝ) (p : StiefelV2 k) :
    ∃ γ : ℝ → StiefelV2 k,
      Continuous γ ∧ γ 0 = p ∧
      γ 1 = stiefelLeftAct (givensMat i j θ) (isOrthogonalMatrix_givensMat hij θ) p := by
  let γ : ℝ → StiefelV2 k := fun t =>
    stiefelLeftAct (givensMat i j (t * θ)) (isOrthogonalMatrix_givensMat hij (t * θ)) p
  have hG_c : ∀ a b : Fin (k + 2), Continuous (fun t : ℝ => givensMat i j (t * θ) a b) := by
    intro a b; unfold givensMat
    by_cases hai : a = i
    · simp only [hai, ↓reduceIte]
      by_cases hbi : b = i
      · simp only [hbi, ↓reduceIte]; exact Real.continuous_cos.comp (continuous_id.mul continuous_const)
      · simp only [hbi, ↓reduceIte]
        by_cases hbj : b = j
        · simp only [hbj, ↓reduceIte]; exact (Real.continuous_sin.comp (continuous_id.mul continuous_const)).neg
        · simp only [hbj, ↓reduceIte]; exact continuous_const
    · simp only [hai, ↓reduceIte]
      by_cases haj : a = j
      · simp only [haj, ↓reduceIte]
        by_cases hbi : b = i
        · simp only [hbi, ↓reduceIte]; exact Real.continuous_sin.comp (continuous_id.mul continuous_const)
        · simp only [hbi, ↓reduceIte]
          by_cases hbj : b = j
          · simp only [hbj, ↓reduceIte]; exact Real.continuous_cos.comp (continuous_id.mul continuous_const)
          · simp only [hbj, ↓reduceIte]; exact continuous_const
      · simp only [haj, ↓reduceIte]; exact continuous_const
  have hγ_c : Continuous γ :=
    Continuous.subtype_mk
      ((continuous_pi (fun a => continuous_finsetSum Finset.univ (fun b _ =>
          (hG_c a b).mul continuous_const))).prodMk
       (continuous_pi (fun a => continuous_finsetSum Finset.univ (fun b _ =>
          (hG_c a b).mul continuous_const)))) _
  refine ⟨γ, hγ_c, ?_, ?_⟩
  · apply Subtype.ext; ext a <;>
    · change matVecMul (givensMat i j (0 * θ)) _ a = _
      rw [zero_mul, matVecMul_givensMat hij 0]; simp
      by_cases h1 : a = i
      · subst h1; simp
      · by_cases h2 : a = j
        · subst h2; simp [h1]
        · simp [h1, h2]
  · apply Subtype.ext; ext a <;>
    · change matVecMul (givensMat i j (1 * θ)) _ a = matVecMul (givensMat i j θ) _ a
      rw [one_mul]

/-- Concatenation of two `[0, 1]`-paths in any topological space. -/
noncomputable def concatPath01 {X : Type*} (γ₁ γ₂ : ℝ → X) (t : ℝ) : X :=
  if t ≤ (1 / 2 : ℝ) then γ₁ (2 * t) else γ₂ (2 * t - 1)

lemma continuous_concatPath01 {X : Type*} [TopologicalSpace X] {γ₁ γ₂ : ℝ → X}
    (h1 : Continuous γ₁) (h2 : Continuous γ₂) (hjoin : γ₁ 1 = γ₂ 0) :
    Continuous (concatPath01 γ₁ γ₂) ∧
    concatPath01 γ₁ γ₂ 0 = γ₁ 0 ∧ concatPath01 γ₁ γ₂ 1 = γ₂ 1 := by
  refine ⟨continuous_if_le continuous_id continuous_const
    (h1.comp (continuous_const.mul continuous_id)).continuousOn
    (h2.comp ((continuous_const.mul continuous_id).sub continuous_const)).continuousOn
    (fun t ht => by subst ht; norm_num [hjoin]), ?_, ?_⟩
  · unfold concatPath01; norm_num
  · unfold concatPath01; norm_num

/-- **Givens Frame Transitivity and Path-Connectedness of `StiefelV2 k` (`k ≥ 1`)**:
For every `k ≥ 1` and every `p : StiefelV2 k`, there exist an orthogonal matrix `Q ∈ O(k + 2)`
mapping `stiefelBaseFrame k ↦ p` AND a continuous path `γ : ℝ → StiefelV2 k` with
`γ 0 = p` and `γ 1 = stiefelBaseFrame k`. -/
theorem exists_orth_frame_and_path_stiefelV2 {k : ℕ} (hk : 1 ≤ k) (p : StiefelV2 k) :
    (∃ (Q : Fin (k + 2) → Fin (k + 2) → ℝ) (hQ : IsOrthogonalMatrix Q),
      stiefelLeftAct Q hQ (stiefelBaseFrame k) = p) ∧
    (∃ γ : ℝ → StiefelV2 k, Continuous γ ∧ γ 0 = p ∧ γ 1 = stiefelBaseFrame k) := by
  -- Step 1: By downward Givens elimination against pivot `i₀ : Fin (k + 2)`, zero out all entries `r > m`
  -- while making entry `i₀` nonnegative when at least one step runs!
  have hgiv_elim : ∀ (i₀ : Fin (k + 2)) (m : ℕ), i₀.1 < m → m ≤ k + 1 →
      ∀ q : StiefelV2 k,
        (∀ r : Fin (k + 2), r.1 < i₀.1 → q.1.1 r = stdBasisVec 0 r ∧ q.1.2 r = stdBasisVec 1 r) →
        ∃ (R : Fin (k + 2) → Fin (k + 2) → ℝ) (hR : IsOrthogonalMatrix R)
          (γ : ℝ → StiefelV2 k),
          Continuous γ ∧ γ 0 = q ∧ γ 1 = stiefelLeftAct R hR q ∧
          (∀ r : Fin (k + 2), r.1 < i₀.1 →
            (stiefelLeftAct R hR q).1.1 r = stdBasisVec 0 r ∧
            (stiefelLeftAct R hR q).1.2 r = stdBasisVec 1 r) ∧
          (0 ≤ (if i₀ = 0 then (stiefelLeftAct R hR q).1.1 i₀ else (stiefelLeftAct R hR q).1.2 i₀)) ∧
          (∀ r : Fin (k + 2), k + 1 - (m - i₀.1) < r.1 →
            (if i₀ = 0 then (stiefelLeftAct R hR q).1.1 r else (stiefelLeftAct R hR q).1.2 r) = 0) := by
    intro i₀ m
    induction m with
    | zero => intro hlt; omega
    | succ m' ih =>
        intro hlt hm_le q hprev
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with rfl | hlt'
        · -- Single elimination step at `j = ⟨k + 1, ...⟩`:
          let j : Fin (k + 2) := ⟨k + 1, by omega⟩
          have hij : i₀ ≠ j := by intro h; have := congrArg Fin.val h; dsimp [j] at this; omega
          let v : Fin (k + 2) → ℝ := if i₀ = 0 then q.1.1 else q.1.2
          obtain ⟨θ, hrot_i, hrot_j⟩ := exists_polar_givens (v i₀) (v j)
          let G := givensMat i₀ j (-θ)
          have hG : IsOrthogonalMatrix G := isOrthogonalMatrix_givensMat hij (-θ)
          obtain ⟨γ, hγ_c, hγ0, hγ1⟩ := continuous_givens_path_stiefelV2 hij (-θ) q
          refine ⟨G, hG, γ, hγ_c, hγ0, hγ1, ?_, ?_, ?_⟩
          · intro r hr
            have hri : r ≠ i₀ := by intro h; subst h; omega
            have hrj : r ≠ j := by intro h; have := congrArg Fin.val h; dsimp [j] at this; omega
            dsimp [stiefelLeftAct]
            rw [matVecMul_givensMat hij (-θ) q.1.1 r, matVecMul_givensMat hij (-θ) q.1.2 r]
            simp [hri, hrj, hprev r hr]
          · by_cases hi0 : i₀ = 0
            · simp only [hi0, ↓reduceIte]
              dsimp [stiefelLeftAct, G]
              rw [matVecMul_givensMat hij (-θ) q.1.1 0]
              simp only [← hi0, ↓reduceIte, Real.cos_neg, Real.sin_neg]
              have : Real.cos θ * q.1.1 i₀ - -Real.sin θ * q.1.1 j =
                  Real.sqrt ((q.1.1 i₀) ^ 2 + (q.1.1 j) ^ 2) := by
                dsimp [v] at hrot_i; simp only [hi0, ↓reduceIte] at hrot_i ⊢; linarith
              rw [this]; exact Real.sqrt_nonneg _
            · simp only [hi0, ↓reduceIte]
              dsimp [stiefelLeftAct, G]
              rw [matVecMul_givensMat hij (-θ) q.1.2 i₀]
              simp only [↓reduceIte, Real.cos_neg, Real.sin_neg]
              have : Real.cos θ * q.1.2 i₀ - -Real.sin θ * q.1.2 j =
                  Real.sqrt ((q.1.2 i₀) ^ 2 + (q.1.2 j) ^ 2) := by
                dsimp [v] at hrot_i; simp only [hi0, ↓reduceIte] at hrot_i; linarith
              rw [this]; exact Real.sqrt_nonneg _
          · intro r hr
            have hr_eq : r = j := by ext; dsimp [j]; omega
            subst hr_eq
            by_cases hi0 : i₀ = 0
            · simp only [hi0, ↓reduceIte]
              dsimp [stiefelLeftAct, G]
              rw [matVecMul_givensMat hij (-θ) q.1.1 j]
              simp only [hij.symm, ↓reduceIte, Real.cos_neg, Real.sin_neg]
              dsimp [v] at hrot_j; simp only [hi0, ↓reduceIte] at hrot_j
              rw [hi0]; linarith
            · simp only [hi0, ↓reduceIte]
              dsimp [stiefelLeftAct, G]
              rw [matVecMul_givensMat hij (-θ) q.1.2 j]
              simp only [hij.symm, ↓reduceIte, Real.cos_neg, Real.sin_neg]
              dsimp [v] at hrot_j; simp only [hi0, ↓reduceIte] at hrot_j
              linarith
        · -- Inductive step: run `ih` first, then eliminate `j = ⟨k + 1 - (m' - i₀.1), ...⟩`!
          obtain ⟨R₁, hR₁, γ₁, hγ₁_c, hγ₁0, hγ₁1, hprev₁, _, hzero₁⟩ :=
            ih hlt' (by omega) q hprev
          let q₁ := stiefelLeftAct R₁ hR₁ q
          let j : Fin (k + 2) := ⟨k + 1 - (m' - i₀.1), by omega⟩
          have hij : i₀ ≠ j := by intro h; have := congrArg Fin.val h; dsimp [j] at this; omega
          let v : Fin (k + 2) → ℝ := if i₀ = 0 then q₁.1.1 else q₁.1.2
          obtain ⟨θ, hrot_i, hrot_j⟩ := exists_polar_givens (v i₀) (v j)
          let G := givensMat i₀ j (-θ)
          have hG : IsOrthogonalMatrix G := isOrthogonalMatrix_givensMat hij (-θ)
          obtain ⟨γ₂, hγ₂_c, hγ₂0, hγ₂1⟩ := continuous_givens_path_stiefelV2 hij (-θ) q₁
          let R := matMul G R₁
          have hR : IsOrthogonalMatrix R := isOrthogonalMatrix_matMul hG hR₁
          have hact_eq : stiefelLeftAct G hG q₁ = stiefelLeftAct R hR q := by
            apply Subtype.ext; simp [q₁, R, stiefelLeftAct, matVecMul_mul]
          obtain ⟨hcat_c, hcat0, hcat1⟩ :=
            continuous_concatPath01 hγ₁_c hγ₂_c (hγ₁1.trans hγ₂0.symm)
          refine ⟨R, hR, concatPath01 γ₁ γ₂, hcat_c, hcat0.trans hγ₁0,
            hcat1.trans (hγ₂1.trans hact_eq), ?_, ?_, ?_⟩
          · intro r hr
            rw [← hact_eq]
            have hri : r ≠ i₀ := by intro h; subst h; omega
            have hrj : r ≠ j := by intro h; have := congrArg Fin.val h; dsimp [j] at this; omega
            dsimp [stiefelLeftAct]
            rw [matVecMul_givensMat hij (-θ) q₁.1.1 r, matVecMul_givensMat hij (-θ) q₁.1.2 r]
            simp only [hri, hrj, ↓reduceIte]
            exact hprev₁ r hr
          · rw [← hact_eq]
            by_cases hi0 : i₀ = 0
            · simp only [hi0, ↓reduceIte]
              dsimp [stiefelLeftAct, G]
              rw [matVecMul_givensMat hij (-θ) q₁.1.1 0]
              simp only [← hi0, ↓reduceIte, Real.cos_neg, Real.sin_neg]
              have : Real.cos θ * q₁.1.1 i₀ - -Real.sin θ * q₁.1.1 j =
                  Real.sqrt ((q₁.1.1 i₀) ^ 2 + (q₁.1.1 j) ^ 2) := by
                dsimp [v] at hrot_i; simp only [hi0, ↓reduceIte] at hrot_i ⊢; linarith
              rw [this]; exact Real.sqrt_nonneg _
            · simp only [hi0, ↓reduceIte]
              dsimp [stiefelLeftAct, G]
              rw [matVecMul_givensMat hij (-θ) q₁.1.2 i₀]
              simp only [↓reduceIte, Real.cos_neg, Real.sin_neg]
              have : Real.cos θ * q₁.1.2 i₀ - -Real.sin θ * q₁.1.2 j =
                  Real.sqrt ((q₁.1.2 i₀) ^ 2 + (q₁.1.2 j) ^ 2) := by
                dsimp [v] at hrot_i; simp only [hi0, ↓reduceIte] at hrot_i; linarith
              rw [this]; exact Real.sqrt_nonneg _
          · intro r hr
            rw [← hact_eq]
            rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr) with hr_eq_val | hr_gt
            · have hr_eq : r = j := by ext; dsimp [j]; omega
              subst hr_eq
              by_cases hi0 : i₀ = 0
              · simp only [hi0, ↓reduceIte]
                dsimp [stiefelLeftAct, G]
                rw [matVecMul_givensMat hij (-θ) q₁.1.1 j]
                simp only [hij.symm, ↓reduceIte, Real.cos_neg, Real.sin_neg]
                dsimp [v] at hrot_j; simp only [hi0, ↓reduceIte] at hrot_j
                rw [hi0]; linarith
              · simp only [hi0, ↓reduceIte]
                dsimp [stiefelLeftAct, G]
                rw [matVecMul_givensMat hij (-θ) q₁.1.2 j]
                simp only [hij.symm, ↓reduceIte, Real.cos_neg, Real.sin_neg]
                dsimp [v] at hrot_j; simp only [hi0, ↓reduceIte] at hrot_j
                linarith
            · have hri : r ≠ i₀ := by intro h; have := congrArg Fin.val h; omega
              have hrj : r ≠ j := by intro h; have := congrArg Fin.val h; dsimp [j] at this; omega
              have hz := hzero₁ r (by omega)
              by_cases hi0 : i₀ = 0
              · simp only [hi0, ↓reduceIte] at hz ⊢
                dsimp [stiefelLeftAct, G]
                rw [matVecMul_givensMat hij (-θ) q₁.1.1 r]
                simp only [hri, hrj, ↓reduceIte]
                exact hz
              · simp only [hi0, ↓reduceIte] at hz ⊢
                dsimp [stiefelLeftAct, G]
                rw [matVecMul_givensMat hij (-θ) q₁.1.2 r]
                simp only [hri, hrj, ↓reduceIte]
                exact hz
  -- Apply `hgiv_elim` first to `i₀ = 0` (`m = k + 1 ≥ 2`), moving `p.1.1` to `stdBasisVec 0`:
  obtain ⟨R_a, hR_a, γ_a, hγ_a_c, hγ_a0, hγ_a1, _, hnn_a, hzero_a⟩ :=
    hgiv_elim 0 (k + 1) (by change 0 < k + 1; omega) (le_refl _) p (fun r hr => by change r.1 < 0 at hr; omega)
  let p_a := stiefelLeftAct R_a hR_a p
  have hp_a_1 : p_a.1.1 = stdBasisVec 0 := by
    have hrest : ∀ r : Fin (k + 2), 0 < r.1 → p_a.1.1 r = 0 := by
      intro r hr; have h := hzero_a r (by change k + 1 - (k + 1 - 0) < r.1; omega)
      simpa using h
    have hsq0 : (p_a.1.1 0) ^ 2 = 1 := by
      have hn := p_a.2.1; unfold vecNormSq at hn
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (k + 2)))] at hn
      have ho : ∑ r ∈ Finset.univ.erase (0 : Fin (k + 2)), (p_a.1.1 r) ^ 2 = 0 :=
        Finset.sum_eq_zero (fun r hr => by
          have hr_ne : r ≠ 0 := Finset.ne_of_mem_erase hr
          have hr_pos : 0 < r.1 := Nat.pos_of_ne_zero (fun h => hr_ne (Fin.ext h))
          rw [hrest r hr_pos]; ring)
      linarith
    have h0_nn : 0 ≤ p_a.1.1 0 := by simpa using hnn_a
    have h0_eq : p_a.1.1 0 = 1 := by nlinarith
    funext r
    by_cases hr0 : r = 0
    · subst hr0; simp [stdBasisVec, h0_eq]
    · have hr_pos : 0 < r.1 := Nat.pos_of_ne_zero (fun h => hr0 (Fin.ext h))
      simp [stdBasisVec, hr0, hrest r hr_pos]
  have hp_a_20 : p_a.1.2 0 = 0 := by
    have hd := p_a.2.2.2
    rw [hp_a_1] at hd
    unfold vecDot stdBasisVec at hd
    rw [Fin.sum_univ_succ] at hd; simpa using hd
  -- Apply `hgiv_elim` second to `i₀ = 1` (`m = k + 1 ≥ 2` since `1 ≤ k`!), moving `p_a.1.2` to `stdBasisVec 1`:
  have h0_val : (0 : Fin (k + 2)).1 = 0 := rfl
  have hi1_val : (1 : Fin (k + 2)).1 = 1 := by
    change 1 % (k + 2) = 1; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨R_b, hR_b, γ_b, hγ_b_c, hγ_b0, hγ_b1, hprev_b, hnn_b, hzero_b⟩ :=
    hgiv_elim 1 (k + 1) (by rw [hi1_val]; omega) (le_refl _) p_a (fun r hr => by
      rw [hi1_val] at hr
      have hr0 : r = 0 := Fin.ext (by rw [h0_val]; omega)
      subst hr0; rw [hp_a_1, hp_a_20]; simp [stdBasisVec])
  let p_b := stiefelLeftAct R_b hR_b p_a
  have h1_ne_0 : (1 : Fin (k + 2)) ≠ 0 := by
    intro h; have := congrArg Fin.val h; rw [hi1_val, h0_val] at this; exact Nat.one_ne_zero this
  have hp_b_eq : p_b = stiefelBaseFrame k := by
    have hpb0 := hprev_b 0 (by rw [hi1_val, h0_val]; exact zero_lt_one)
    have hrest2 : ∀ r : Fin (k + 2), 1 < r.1 → p_b.1.2 r = 0 := by
      intro r hr
      have h := hzero_b r (by rw [hi1_val]; omega)
      simpa [h1_ne_0] using h
    have hrest1 : ∀ r : Fin (k + 2), 0 < r.1 → p_b.1.1 r = 0 := by
      intro r hr
      have hn1 := p_b.2.1; unfold vecNormSq at hn1
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (k + 2)))] at hn1
      have h01 : p_b.1.1 0 = 1 := by simpa [stdBasisVec] using hpb0.1
      rw [h01] at hn1
      have hne0 : r ≠ 0 := by intro h; rw [h, h0_val] at hr; exact Nat.lt_irrefl 0 hr
      have hle := Finset.single_le_sum (f := fun s : Fin (k + 2) => (p_b.1.1 s) ^ 2)
        (fun _ _ => sq_nonneg _)
        (Finset.mem_erase.mpr ⟨hne0, Finset.mem_univ r⟩)
      nlinarith
    have hsq1 : (p_b.1.2 1) ^ 2 = 1 := by
      have hn2 := p_b.2.2.1; unfold vecNormSq at hn2
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : Fin (k + 2)))] at hn2
      have ho : ∑ r ∈ Finset.univ.erase (1 : Fin (k + 2)), (p_b.1.2 r) ^ 2 = 0 :=
        Finset.sum_eq_zero (fun r hr => by
          have hr_ne1 : r ≠ 1 := Finset.ne_of_mem_erase hr
          rcases Nat.eq_zero_or_pos r.1 with hr0_v | hr_pos
          · have hr0 : r = 0 := Fin.ext hr0_v
            subst hr0; have : p_b.1.2 0 = 0 := by simpa [stdBasisVec] using hpb0.2
            rw [this]; ring
          · have hr_gt1 : 1 < r.1 := by
              rcases lt_or_eq_of_le (Nat.succ_le_of_lt hr_pos) with hgt | heq
              · exact hgt
              · exact absurd (Fin.ext (heq.symm.trans hi1_val.symm)) hr_ne1
            rw [hrest2 r hr_gt1]; ring)
      linarith
    have h1_nn : 0 ≤ p_b.1.2 1 := by simpa [h1_ne_0] using hnn_b
    have h1_eq : p_b.1.2 1 = 1 := by nlinarith
    apply Subtype.ext; ext r
    · change p_b.1.1 r = stdBasisVec 0 r
      by_cases hr0 : r = 0
      · subst hr0; exact hpb0.1
      · have hr_pos : 0 < r.1 := Nat.pos_of_ne_zero (fun h => hr0 (Fin.ext h))
        simp [stdBasisVec, hr0, hrest1 r hr_pos]
    · change p_b.1.2 r = stdBasisVec 1 r
      by_cases hr1 : r = 1
      · subst hr1; simp [stdBasisVec, h1_eq]
      · rcases Nat.eq_zero_or_pos r.1 with hr0_v | hr_pos
        · have hr0 : r = 0 := Fin.ext hr0_v
          subst hr0; exact hpb0.2
        · have hr_gt1 : 1 < r.1 := by
            rcases lt_or_eq_of_le (Nat.succ_le_of_lt hr_pos) with hgt | heq
            · exact hgt
            · exact absurd (Fin.ext (heq.symm.trans hi1_val.symm)) hr1
          simp [stdBasisVec, hr1, hrest2 r hr_gt1]
  let R := matMul R_b R_a
  have hR : IsOrthogonalMatrix R := isOrthogonalMatrix_matMul hR_b hR_a
  have hRp : stiefelLeftAct R hR p = stiefelBaseFrame k := by
    have hmul_act : stiefelLeftAct R hR p = p_b := by
      apply Subtype.ext; simp [R, p_b, p_a, stiefelLeftAct, matVecMul_mul]
    exact hmul_act.trans hp_b_eq
  let Q := matTranspose R
  have hQ : IsOrthogonalMatrix Q := isOrthogonalMatrix_transpose hR
  have hQ_base : stiefelLeftAct Q hQ (stiefelBaseFrame k) = p := by
    rw [← hRp]
    apply Subtype.ext; ext r <;>
    · change matVecMul (matTranspose R) (matVecMul R _) r = _
      rw [isOrthogonalMatrix_transpose_left_inv hR]
  obtain ⟨hcat_c, hcat0, hcat1⟩ :=
    continuous_concatPath01 hγ_a_c hγ_b_c (hγ_a1.trans hγ_b0.symm)
  refine ⟨⟨Q, hQ, hQ_base⟩, ⟨concatPath01 γ_a γ_b, hcat_c, hcat0.trans hγ_a0,
    hcat1.trans (hγ_b1.trans hp_b_eq)⟩⟩

/-- General path-to-base connectedness criterion on any topological space `X` using only
`isPreconnected_Icc.image`. -/
lemma isConnected_of_continuous_path_to_base {X : Type*} [TopologicalSpace X]
    {S : Set X} {b : X} (hb : b ∈ S)
    (hpath : ∀ x ∈ S, ∃ γ : ℝ → X, Continuous γ ∧ (∀ t : ℝ, γ t ∈ S) ∧ γ 0 = x ∧ γ 1 = b) :
    IsConnected S := by
  refine ⟨⟨b, hb⟩, fun u v hu hv hSuv ⟨x₁, hx₁S, hx₁u⟩ ⟨x₂, hx₂S, hx₂v⟩ => ?_⟩
  rcases hSuv hb with hbu | hbv
  · obtain ⟨γ, hγ_c, hγS, hγ0, hγ1⟩ := hpath x₂ hx₂S
    have hpre : IsPreconnected (γ '' Set.Icc (0 : ℝ) 1) :=
      isPreconnected_Icc.image γ hγ_c.continuousOn
    have hsub : γ '' Set.Icc (0 : ℝ) 1 ⊆ v ∪ u := fun y ⟨t, _, hty⟩ => by
      rw [← hty]; exact (Set.union_comm u v) ▸ hSuv (hγS t)
    have h0 : x₂ ∈ (γ '' Set.Icc (0 : ℝ) 1) ∩ v :=
      ⟨⟨0, ⟨le_refl 0, zero_le_one⟩, hγ0⟩, hx₂v⟩
    have h1 : b ∈ (γ '' Set.Icc (0 : ℝ) 1) ∩ u :=
      ⟨⟨1, ⟨zero_le_one, le_refl 1⟩, hγ1⟩, hbu⟩
    obtain ⟨z, ⟨⟨t, _, rfl⟩, hzv, hzu⟩⟩ := hpre v u hv hu hsub ⟨x₂, h0⟩ ⟨b, h1⟩
    exact ⟨γ t, hγS t, hzu, hzv⟩
  · obtain ⟨γ, hγ_c, hγS, hγ0, hγ1⟩ := hpath x₁ hx₁S
    have hpre : IsPreconnected (γ '' Set.Icc (0 : ℝ) 1) :=
      isPreconnected_Icc.image γ hγ_c.continuousOn
    have hsub : γ '' Set.Icc (0 : ℝ) 1 ⊆ u ∪ v := fun y ⟨t, _, hty⟩ => by
      rw [← hty]; exact hSuv (hγS t)
    have h0 : x₁ ∈ (γ '' Set.Icc (0 : ℝ) 1) ∩ u :=
      ⟨⟨0, ⟨le_refl 0, zero_le_one⟩, hγ0⟩, hx₁u⟩
    have h1 : b ∈ (γ '' Set.Icc (0 : ℝ) 1) ∩ v :=
      ⟨⟨1, ⟨zero_le_one, le_refl 1⟩, hγ1⟩, hbv⟩
    obtain ⟨z, ⟨⟨t, _, rfl⟩, hzu, hzv⟩⟩ := hpre u v hu hv hsub ⟨x₁, h0⟩ ⟨b, h1⟩
    exact ⟨γ t, hγS t, hzu, hzv⟩

/-- Sum of two `TwiceDiffAmbientFunction d`s. -/
def TwiceDiffAmbientFunction.add {d : ℕ} (F G : TwiceDiffAmbientFunction d) :
    TwiceDiffAmbientFunction d where
  val := fun x => F.val x + G.val x
  grad := fun x i => F.grad x i + G.grad x i
  hess := fun x i j => F.hess x i j + G.hess x i j
  grad_continuous := continuous_pi (fun i =>
    ((continuous_apply i).comp F.grad_continuous).add ((continuous_apply i).comp G.grad_continuous))
  hess_continuous := continuous_pi (fun i => continuous_pi (fun j =>
    ((continuous_apply j).comp ((continuous_apply i).comp F.hess_continuous)).add
    ((continuous_apply j).comp ((continuous_apply i).comp G.hess_continuous))))
  hess_symm := fun x i j => by rw [F.hess_symm x i j, G.hess_symm x i j]
  hasDerivAt_val := fun x v =>
    (phd_add (F.hasDerivAt_val x v) (G.hasDerivAt_val x v)).congr_deriv (by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun _ _ => by ring))
  hasDerivAt_grad := fun x v i =>
    (phd_add (F.hasDerivAt_grad x v i) (G.hasDerivAt_grad x v i)).congr_deriv (by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun _ _ => by ring))

/-- Difference of two `TwiceDiffAmbientFunction d`s. -/
def TwiceDiffAmbientFunction.sub {d : ℕ} (F G : TwiceDiffAmbientFunction d) :
    TwiceDiffAmbientFunction d where
  val := fun x => F.val x - G.val x
  grad := fun x i => F.grad x i - G.grad x i
  hess := fun x i j => F.hess x i j - G.hess x i j
  grad_continuous := continuous_pi (fun i =>
    ((continuous_apply i).comp F.grad_continuous).sub ((continuous_apply i).comp G.grad_continuous))
  hess_continuous := continuous_pi (fun i => continuous_pi (fun j =>
    ((continuous_apply j).comp ((continuous_apply i).comp F.hess_continuous)).sub
    ((continuous_apply j).comp ((continuous_apply i).comp G.hess_continuous))))
  hess_symm := fun x i j => by rw [F.hess_symm x i j, G.hess_symm x i j]
  hasDerivAt_val := fun x v =>
    (phd_sub (F.hasDerivAt_val x v) (G.hasDerivAt_val x v)).congr_deriv (by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun _ _ => by ring))
  hasDerivAt_grad := fun x v i =>
    (phd_sub (F.hasDerivAt_grad x v i) (G.hasDerivAt_grad x v i)).congr_deriv (by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun _ _ => by ring))

/-- Scalar multiple `c * F` of a `TwiceDiffAmbientFunction d`. -/
def TwiceDiffAmbientFunction.smul {d : ℕ} (c : ℝ) (F : TwiceDiffAmbientFunction d) :
    TwiceDiffAmbientFunction d where
  val := fun x => c * F.val x
  grad := fun x i => c * F.grad x i
  hess := fun x i j => c * F.hess x i j
  grad_continuous := continuous_pi (fun i =>
    continuous_const.mul ((continuous_apply i).comp F.grad_continuous))
  hess_continuous := continuous_pi (fun i => continuous_pi (fun j =>
    continuous_const.mul ((continuous_apply j).comp ((continuous_apply i).comp F.hess_continuous))))
  hess_symm := fun x i j => by rw [F.hess_symm x i j]
  hasDerivAt_val := fun x v =>
    (phd_const_mul c (F.hasDerivAt_val x v)).congr_deriv (by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring))
  hasDerivAt_grad := fun x v i =>
    (phd_const_mul c (F.hasDerivAt_grad x v i)).congr_deriv (by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring))

/-- Pointwise square `F²` of a `TwiceDiffAmbientFunction d`. -/
noncomputable def TwiceDiffAmbientFunction.sq {d : ℕ} (F : TwiceDiffAmbientFunction d) :
    TwiceDiffAmbientFunction d where
  val := fun x => (F.val x) ^ 2
  grad := fun x i => 2 * F.val x * F.grad x i
  hess := fun x i j => 2 * (F.grad x i * F.grad x j + F.val x * F.hess x i j)
  grad_continuous := continuous_pi (fun i =>
    (continuous_const.mul F.continuous_val).mul ((continuous_apply i).comp F.grad_continuous))
  hess_continuous := continuous_pi (fun i => continuous_pi (fun j =>
    continuous_const.mul
      ((((continuous_apply i).comp F.grad_continuous).mul
          ((continuous_apply j).comp F.grad_continuous)).add
        (F.continuous_val.mul
          ((continuous_apply j).comp ((continuous_apply i).comp F.hess_continuous))))))
  hess_symm := fun x i j => by rw [F.hess_symm x i j]; ring
  hasDerivAt_val := fun x v => by
    have hx0 : (fun i => x i + (0 : ℝ) * v i) = x := by funext i; ring
    refine (phd_sq (F.hasDerivAt_val x v)).congr_deriv ?_
    rw [hx0, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  hasDerivAt_grad := fun x v i => by
    have hx0 : (fun j => x j + (0 : ℝ) * v j) = x := by funext j; ring
    have hd := phd_const_mul 2 (phd_mul (F.hasDerivAt_val x v) (F.hasDerivAt_grad x v i))
    have hfn : (fun t : ℝ => 2 * (F.val (fun j => x j + t * v j) * F.grad (fun j => x j + t * v j) i)) =
        (fun t : ℝ => 2 * F.val (fun j => x j + t * v j) * F.grad (fun j => x j + t * v j) i) := by
      funext t; ring
    rw [hfn] at hd
    refine hd.congr_deriv ?_
    rw [hx0, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)

lemma fin_sum_add_nat (n : ℕ) :
    ∀ (m : ℕ) (g : Fin (n + m) → ℝ),
      (∑ a : Fin (n + m), g a) =
        (∑ i : Fin n, g ⟨i.1, by omega⟩) + (∑ j : Fin m, g ⟨n + j.1, by omega⟩)
  | 0, g => by simp
  | m + 1, g => by
      have hl : (∑ a : Fin (n + (m + 1)), g a) =
          (∑ a : Fin (n + m), g ⟨a.1, by omega⟩) + g ⟨n + m, by omega⟩ :=
        Fin.sum_univ_castSucc (n := n + m) g
      have hr : (∑ j : Fin (m + 1), g ⟨n + j.1, by omega⟩) =
          (∑ j : Fin m, g ⟨n + j.1, by omega⟩) + g ⟨n + m, by omega⟩ :=
        Fin.sum_univ_castSucc (n := m) (fun j : Fin (m + 1) => g ⟨n + j.1, by omega⟩)
      rw [hl, hr, fin_sum_add_nat n m (fun a => g ⟨a.1, by omega⟩)]
      ring

lemma fin_sum_split_nat (n m : ℕ) {N : ℕ} (hN : N = n + m) (g : Fin N → ℝ) :
    (∑ a : Fin N, g a) =
      (∑ i : Fin n, g ⟨i.1, by omega⟩) + (∑ j : Fin m, g ⟨n + j.1, by omega⟩) := by
  cases hN
  exact fin_sum_add_nat n m g

/-- Block coordinate embeddings and split/join maps between `ℝ^{k+2} × ℝ^{k+2}` and `ℝ^{2k+4}`. -/
def fkmLeftIdx (k : ℕ) (i : Fin (k + 2)) : Fin (2 * k + 4) := ⟨i.1, by omega⟩

def fkmRightIdx (k : ℕ) (i : Fin (k + 2)) : Fin (2 * k + 4) := ⟨k + 2 + i.1, by omega⟩

def fkmFlipIdx (k : ℕ) (a : Fin (2 * k + 4)) : Fin (2 * k + 4) :=
  if h : a.1 < k + 2 then ⟨k + 2 + a.1, by omega⟩ else ⟨a.1 - (k + 2), by omega⟩

lemma fkmFlipIdx_invol (k : ℕ) (a : Fin (2 * k + 4)) :
    fkmFlipIdx k (fkmFlipIdx k a) = a := by
  unfold fkmFlipIdx
  by_cases ha : a.1 < k + 2
  · simp only [ha, ↓reduceDIte]
    have h2 : ¬ (k + 2 + a.1 < k + 2) := by omega
    simp only [h2, ↓reduceDIte]
    ext; dsimp; omega
  · simp only [ha, ↓reduceDIte]
    have h2 : a.1 - (k + 2) < k + 2 := by omega
    simp only [h2, ↓reduceDIte]
    ext; dsimp; omega

lemma fkmFlipIdx_ne_self (k : ℕ) (a : Fin (2 * k + 4)) :
    fkmFlipIdx k a ≠ a := by
  intro h; have hv := congrArg Fin.val h
  unfold fkmFlipIdx at hv
  by_cases ha : a.1 < k + 2
  · rw [dite_eq_left ha] at hv; dsimp at hv; omega
  · rw [dite_eq_right ha] at hv; dsimp at hv; omega

def fkmLeft (k : ℕ) (x : Fin (2 * k + 4) → ℝ) (i : Fin (k + 2)) : ℝ := x (fkmLeftIdx k i)

def fkmRight (k : ℕ) (x : Fin (2 * k + 4) → ℝ) (i : Fin (k + 2)) : ℝ := x (fkmRightIdx k i)

def fkmJoin (k : ℕ) (z w : Fin (k + 2) → ℝ) (a : Fin (2 * k + 4)) : ℝ :=
  if h : a.1 < k + 2 then z ⟨a.1, h⟩ else w ⟨a.1 - (k + 2), by omega⟩

@[simp] lemma fkmJoin_leftIdx (k : ℕ) (z w : Fin (k + 2) → ℝ) (i : Fin (k + 2)) :
    fkmJoin k z w (fkmLeftIdx k i) = z i := by
  unfold fkmJoin fkmLeftIdx; simp [i.2]

@[simp] lemma fkmJoin_rightIdx (k : ℕ) (z w : Fin (k + 2) → ℝ) (i : Fin (k + 2)) :
    fkmJoin k z w (fkmRightIdx k i) = w i := by
  unfold fkmJoin fkmRightIdx
  have h : ¬ (k + 2 + i.1 < k + 2) := by omega
  simp only [h, ↓reduceDIte]
  congr 1; ext; dsimp; omega

@[simp] lemma fkmLeft_join (k : ℕ) (z w : Fin (k + 2) → ℝ) :
    fkmLeft k (fkmJoin k z w) = z := by
  funext i; exact fkmJoin_leftIdx k z w i

@[simp] lemma fkmRight_join (k : ℕ) (z w : Fin (k + 2) → ℝ) :
    fkmRight k (fkmJoin k z w) = w := by
  funext i; exact fkmJoin_rightIdx k z w i

lemma fkmJoin_left_right (k : ℕ) (x : Fin (2 * k + 4) → ℝ) :
    fkmJoin k (fkmLeft k x) (fkmRight k x) = x := by
  funext a; unfold fkmJoin fkmLeft fkmRight fkmLeftIdx fkmRightIdx
  by_cases ha : a.1 < k + 2
  · simp [ha]
  · simp only [ha, ↓reduceDIte]
    congr 1; ext; dsimp; omega

lemma fkm_sum_split (k : ℕ) (g : Fin (2 * k + 4) → ℝ) :
    (∑ a : Fin (2 * k + 4), g a) =
      (∑ i : Fin (k + 2), g (fkmLeftIdx k i)) + (∑ i : Fin (k + 2), g (fkmRightIdx k i)) :=
  fin_sum_split_nat (k + 2) (k + 2) (by omega) g

lemma vecDot_fkm_split (k : ℕ) (x y : Fin (2 * k + 4) → ℝ) :
    vecDot x y = vecDot (fkmLeft k x) (fkmLeft k y) + vecDot (fkmRight k x) (fkmRight k y) := by
  unfold vecDot fkmLeft fkmRight
  exact fkm_sum_split k (fun a => x a * y a)

lemma vecNormSq_fkm_split (k : ℕ) (x : Fin (2 * k + 4) → ℝ) :
    vecNormSq x = vecNormSq (fkmLeft k x) + vecNormSq (fkmRight k x) := by
  unfold vecNormSq fkmLeft fkmRight
  exact fkm_sum_split k (fun a => (x a) ^ 2)

lemma vecDot_fkmJoin (k : ℕ) (z₁ w₁ z₂ w₂ : Fin (k + 2) → ℝ) :
    vecDot (fkmJoin k z₁ w₁) (fkmJoin k z₂ w₂) = vecDot z₁ z₂ + vecDot w₁ w₂ := by
  rw [vecDot_fkm_split, fkmLeft_join, fkmLeft_join, fkmRight_join, fkmRight_join]

lemma vecNormSq_fkmJoin (k : ℕ) (z w : Fin (k + 2) → ℝ) :
    vecNormSq (fkmJoin k z w) = vecNormSq z + vecNormSq w := by
  rw [vecNormSq_fkm_split, fkmLeft_join, fkmRight_join]

lemma phd_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {f' : ι → ℝ} {t₀ : ℝ}
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t₀) :
    HasDerivAt (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, f' i) t₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t₀ (0 : ℝ)
  | @insert a s' ha ih =>
      have h1 := phd_add (hf a (Finset.mem_insert_self a s'))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
      simpa [Finset.sum_insert ha] using h1

/-- General constant-Hessian symmetric quadratic form `x ↦ ∑_a x_a * (A x)_a` on `ℝ^d`
(`A_{ab} = A_{ba}`), producing `fkmR`, `fkmQ0`, and `fkmQ1` uniformly. -/
def symmQuadAmbientFunction {d : ℕ} (A : Fin d → Fin d → ℝ)
    (hAsymm : ∀ a b : Fin d, A a b = A b a) : TwiceDiffAmbientFunction d where
  val := fun x => ∑ a : Fin d, ∑ b : Fin d, x a * A a b * x b
  grad := fun x a => 2 * ∑ b : Fin d, A a b * x b
  hess := fun _ a b => 2 * A a b
  grad_continuous := continuous_pi (fun a =>
    continuous_const.mul (continuous_finsetSum Finset.univ (fun b _ =>
      continuous_const.mul (continuous_apply b))))
  hess_continuous := continuous_const
  hess_symm := fun _ a b => by rw [hAsymm a b]
  hasDerivAt_val := fun x v => by
    have hlin : ∀ c : Fin d, HasDerivAt (fun t : ℝ => x c + t * v c) (v c) 0 := fun c =>
      (phd_add (hasDerivAt_const (0 : ℝ) (x c))
        (phd_mul (hasDerivAt_id' (0 : ℝ)) (hasDerivAt_const (0 : ℝ) (v c)))).congr_deriv (by ring)
    have hd_term : ∀ (a b : Fin d),
        HasDerivAt (fun t : ℝ => (x a + t * v a) * A a b * (x b + t * v b))
          (v a * A a b * x b + x a * A a b * v b) 0 := by
      intro a b
      have ha : HasDerivAt (fun t : ℝ => (x a + t * v a) * A a b) (v a * A a b) 0 :=
        (phd_mul (hlin a) (hasDerivAt_const (0 : ℝ) (A a b))).congr_deriv (by ring)
      exact (phd_mul ha (hlin b)).congr_deriv (by ring)
    have hd_sum :
        HasDerivAt (fun t : ℝ => ∑ a : Fin d, ∑ b : Fin d, (x a + t * v a) * A a b * (x b + t * v b))
          (∑ a : Fin d, ∑ b : Fin d, (v a * A a b * x b + x a * A a b * v b)) 0 :=
      phd_finset_sum Finset.univ (fun a _ => phd_finset_sum Finset.univ (fun b _ => hd_term a b))
    refine hd_sum.congr_deriv ?_
    simp_rw [Finset.sum_add_distrib]
    have hswap :
        (∑ a : Fin d, ∑ b : Fin d, x a * A a b * v b) =
          ∑ a : Fin d, ∑ b : Fin d, v a * A a b * x b := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
      rw [hAsymm b a]; ring
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun b _ => by ring)
  hasDerivAt_grad := fun x v a => by
    have hlin : ∀ c : Fin d, HasDerivAt (fun t : ℝ => x c + t * v c) (v c) 0 := fun c =>
      (phd_add (hasDerivAt_const (0 : ℝ) (x c))
        (phd_mul (hasDerivAt_id' (0 : ℝ)) (hasDerivAt_const (0 : ℝ) (v c)))).congr_deriv (by ring)
    have hd :
        HasDerivAt (fun t : ℝ => 2 * ∑ b : Fin d, A a b * (x b + t * v b))
          (2 * ∑ b : Fin d, A a b * v b) 0 :=
      phd_const_mul 2 (phd_finset_sum Finset.univ (fun b _ => phd_const_mul (A a b) (hlin b)))
    refine hd.congr_deriv ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun b _ => by ring)

/-- Quadratic radial form `R(x) = |z|² + |w|² = |x|²` on `ℝ^{2k+4}`. -/
def fkmR (k : ℕ) : TwiceDiffAmbientFunction (2 * k + 4) :=
  symmQuadAmbientFunction (fun a b => if a = b then (1 : ℝ) else 0)
    (fun a b => by
      by_cases h : a = b
      · subst h; rfl
      · have hba : b ≠ a := Ne.symm h; simp [h, hba])

/-- Split difference quadratic form `q₀(z, w) = |z|² - |w|²` on `ℝ^{2k+4}`. -/
def fkmQ0 (k : ℕ) : TwiceDiffAmbientFunction (2 * k + 4) :=
  symmQuadAmbientFunction
    (fun a b => if a = b then (if a.1 < k + 2 then (1 : ℝ) else -1) else 0)
    (fun a b => by
      by_cases h : a = b
      · subst h; rfl
      · have hba : b ≠ a := Ne.symm h; simp [h, hba])

/-- Bilinear pairing quadratic form `q₁(z, w) = 2 ⟨z, w⟩` on `ℝ^{2k+4}`. -/
def fkmQ1 (k : ℕ) : TwiceDiffAmbientFunction (2 * k + 4) :=
  symmQuadAmbientFunction
    (fun a b => if b = fkmFlipIdx k a then (1 : ℝ) else 0)
    (fun a b => by
      have hiff : (b = fkmFlipIdx k a) ↔ (a = fkmFlipIdx k b) :=
        ⟨fun h => by rw [h, fkmFlipIdx_invol], fun h => by rw [h, fkmFlipIdx_invol]⟩
      simp only [hiff])

lemma fkmR_val_grad (k : ℕ) (x : Fin (2 * k + 4) → ℝ) :
    (fkmR k).val x = vecNormSq x ∧
    (∀ a : Fin (2 * k + 4), (fkmR k).grad x a = 2 * x a) := by
  have hrow : ∀ a : Fin (2 * k + 4),
      (∑ b : Fin (2 * k + 4), (if a = b then (1 : ℝ) else 0) * x b) = x a := by
    intro a
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
    have hoff : ∑ b ∈ Finset.univ.erase a, (if a = b then (1 : ℝ) else 0) * x b = 0 :=
      Finset.sum_eq_zero (fun b hb => by simp [Ne.symm (Finset.ne_of_mem_erase hb)])
    rw [hoff, add_zero]; simp
  refine ⟨?_, fun a => by dsimp [fkmR, symmQuadAmbientFunction]; rw [hrow a]⟩
  dsimp [fkmR, symmQuadAmbientFunction]; unfold vecNormSq
  refine Finset.sum_congr rfl (fun a _ => ?_)
  have : (∑ b : Fin (2 * k + 4), x a * (if a = b then (1 : ℝ) else 0) * x b) =
      x a * ∑ b : Fin (2 * k + 4), (if a = b then (1 : ℝ) else 0) * x b := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [this, hrow a]; ring

lemma fkmQ0_val_grad (k : ℕ) (x : Fin (2 * k + 4) → ℝ) :
    (fkmQ0 k).val x = vecNormSq (fkmLeft k x) - vecNormSq (fkmRight k x) ∧
    (fkmQ0 k).grad x =
      fkmJoin k (fun i => 2 * fkmLeft k x i) (fun i => -2 * fkmRight k x i) := by
  have hrow : ∀ a : Fin (2 * k + 4),
      (∑ b : Fin (2 * k + 4),
        (if a = b then (if a.1 < k + 2 then (1 : ℝ) else -1) else 0) * x b) =
        (if a.1 < k + 2 then (1 : ℝ) else -1) * x a := by
    intro a
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
    have hoff : ∑ b ∈ Finset.univ.erase a,
        (if a = b then (if a.1 < k + 2 then (1 : ℝ) else -1) else 0) * x b = 0 :=
      Finset.sum_eq_zero (fun b hb => by simp [Ne.symm (Finset.ne_of_mem_erase hb)])
    rw [hoff, add_zero]; simp
  constructor
  · dsimp [fkmQ0, symmQuadAmbientFunction]
    have h1 : (∑ a : Fin (2 * k + 4),
        ∑ b : Fin (2 * k + 4),
          x a * (if a = b then (if a.1 < k + 2 then (1 : ℝ) else -1) else 0) * x b) =
        ∑ a : Fin (2 * k + 4), (if a.1 < k + 2 then (1 : ℝ) else -1) * (x a) ^ 2 := by
      refine Finset.sum_congr rfl (fun a _ => ?_)
      have : (∑ b : Fin (2 * k + 4),
          x a * (if a = b then (if a.1 < k + 2 then (1 : ℝ) else -1) else 0) * x b) =
          x a * ∑ b : Fin (2 * k + 4),
            (if a = b then (if a.1 < k + 2 then (1 : ℝ) else -1) else 0) * x b := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      rw [this, hrow a]; ring
    rw [h1, fkm_sum_split k]
    unfold vecNormSq fkmLeft fkmRight fkmLeftIdx fkmRightIdx
    have hl : (∑ i : Fin (k + 2),
        (if (⟨i.1, by omega⟩ : Fin (2 * k + 4)).1 < k + 2 then (1 : ℝ) else -1) *
          (x ⟨i.1, by omega⟩) ^ 2) =
        ∑ i : Fin (k + 2), (x ⟨i.1, by omega⟩) ^ 2 :=
      Finset.sum_congr rfl (fun i _ => by simp [i.2])
    have hr : (∑ i : Fin (k + 2),
        (if (⟨k + 2 + i.1, by omega⟩ : Fin (2 * k + 4)).1 < k + 2 then (1 : ℝ) else -1) *
          (x ⟨k + 2 + i.1, by omega⟩) ^ 2) =
        -(∑ i : Fin (k + 2), (x ⟨k + 2 + i.1, by omega⟩) ^ 2) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hlt : ¬ (k + 2 + i.1 < k + 2) := by omega
      simp [hlt]
    rw [hl, hr]; ring
  · funext a
    dsimp [fkmQ0, symmQuadAmbientFunction]
    rw [hrow a]
    unfold fkmJoin fkmLeft fkmRight fkmLeftIdx fkmRightIdx
    by_cases ha : a.1 < k + 2
    · simp [ha]
    · simp only [ha, ↓reduceDIte, ↓reduceIte]
      have hidx : (⟨k + 2 + (a.1 - (k + 2)), by omega⟩ : Fin (2 * k + 4)) = a := by
        ext; dsimp; omega
      rw [hidx]; ring

lemma fkmQ1_val_grad (k : ℕ) (x : Fin (2 * k + 4) → ℝ) :
    (fkmQ1 k).val x = 2 * vecDot (fkmLeft k x) (fkmRight k x) ∧
    (fkmQ1 k).grad x =
      fkmJoin k (fun i => 2 * fkmRight k x i) (fun i => 2 * fkmLeft k x i) := by
  have hrow : ∀ a : Fin (2 * k + 4),
      (∑ b : Fin (2 * k + 4), (if b = fkmFlipIdx k a then (1 : ℝ) else 0) * x b) =
        x (fkmFlipIdx k a) := by
    intro a
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (fkmFlipIdx k a))]
    have hoff : ∑ b ∈ Finset.univ.erase (fkmFlipIdx k a),
        (if b = fkmFlipIdx k a then (1 : ℝ) else 0) * x b = 0 :=
      Finset.sum_eq_zero (fun b hb => by simp [Finset.ne_of_mem_erase hb])
    rw [hoff, add_zero]; simp
  constructor
  · dsimp [fkmQ1, symmQuadAmbientFunction]
    have h1 : (∑ a : Fin (2 * k + 4),
        ∑ b : Fin (2 * k + 4),
          x a * (if b = fkmFlipIdx k a then (1 : ℝ) else 0) * x b) =
        ∑ a : Fin (2 * k + 4), x a * x (fkmFlipIdx k a) := by
      refine Finset.sum_congr rfl (fun a _ => ?_)
      have : (∑ b : Fin (2 * k + 4),
          x a * (if b = fkmFlipIdx k a then (1 : ℝ) else 0) * x b) =
          x a * ∑ b : Fin (2 * k + 4), (if b = fkmFlipIdx k a then (1 : ℝ) else 0) * x b := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      rw [this, hrow a]
    rw [h1, fkm_sum_split k]
    unfold vecDot fkmLeft fkmRight
    have hl : (∑ i : Fin (k + 2), x (fkmLeftIdx k i) * x (fkmFlipIdx k (fkmLeftIdx k i))) =
        ∑ i : Fin (k + 2), x (fkmLeftIdx k i) * x (fkmRightIdx k i) :=
      Finset.sum_congr rfl (fun i _ => by
        have hf : fkmFlipIdx k (fkmLeftIdx k i) = fkmRightIdx k i := by
          unfold fkmFlipIdx fkmLeftIdx fkmRightIdx; simp [i.2]
        rw [hf])
    have hr : (∑ i : Fin (k + 2), x (fkmRightIdx k i) * x (fkmFlipIdx k (fkmRightIdx k i))) =
        ∑ i : Fin (k + 2), x (fkmLeftIdx k i) * x (fkmRightIdx k i) :=
      Finset.sum_congr rfl (fun i _ => by
        have hf : fkmFlipIdx k (fkmRightIdx k i) = fkmLeftIdx k i := by
          unfold fkmFlipIdx fkmLeftIdx fkmRightIdx
          have hlt : ¬ (k + 2 + i.1 < k + 2) := by omega
          simp only [hlt, ↓reduceDIte]
          ext; dsimp; omega
        rw [hf, mul_comm])
    rw [hl, hr]; ring
  · funext a
    dsimp [fkmQ1, symmQuadAmbientFunction]
    rw [hrow a]
    unfold fkmJoin fkmLeft fkmRight fkmLeftIdx fkmRightIdx fkmFlipIdx
    by_cases ha : a.1 < k + 2
    · simp [ha]
    · simp [ha]

/-- Quartic `(1, k)` FKM minimal coupling constant `α_k = 1 / (k + 1)`. -/
noncomputable def fkmAlpha (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

/-- Quartic `(1, k)` Ferus–Karcher–Münzner defining polynomial
`Φ_k(z, w) = (1 / (k + 1)) (|z|² + |w|²)² - ((|z|² - |w|²)² + 4 ⟨z, w⟩²)` on `ℝ^{2k+4}`. -/
noncomputable def quarticFKMPhi (k : ℕ) : TwiceDiffAmbientFunction (2 * k + 4) :=
  (TwiceDiffAmbientFunction.smul (fkmAlpha k) (TwiceDiffAmbientFunction.sq (fkmR k))).sub
    ((TwiceDiffAmbientFunction.sq (fkmQ0 k)).add (TwiceDiffAmbientFunction.sq (fkmQ1 k)))

lemma quarticFKMPhi_val (k : ℕ) (x : Fin (2 * k + 4) → ℝ) :
    (quarticFKMPhi k).val x =
      fkmAlpha k * (vecNormSq x) ^ 2 -
        ((vecNormSq (fkmLeft k x) - vecNormSq (fkmRight k x)) ^ 2 +
          (2 * vecDot (fkmLeft k x) (fkmRight k x)) ^ 2) := by
  change fkmAlpha k * ((fkmR k).val x) ^ 2 - (((fkmQ0 k).val x) ^ 2 + ((fkmQ1 k).val x) ^ 2) = _
  rw [(fkmR_val_grad k x).1, (fkmQ0_val_grad k x).1, (fkmQ1_val_grad k x).1]

/-- Principal-radius parameters `γ_k = 1/√(k+1)`, `r₁ = √((1 + γ_k)/2)`, `r₂ = √((1 - γ_k)/2)`,
and inverse fiber weights `c₁ = 1/r₁²`, `c₂ = 1/r₂²` of `M_{1,k}^{2k+2}`. -/
noncomputable def fkmGamma (k : ℕ) : ℝ := 1 / Real.sqrt ((k : ℝ) + 1)

noncomputable def fkmR1 (k : ℕ) : ℝ := Real.sqrt ((1 + fkmGamma k) / 2)

noncomputable def fkmR2 (k : ℕ) : ℝ := Real.sqrt ((1 - fkmGamma k) / 2)

noncomputable def fkmC1 (k : ℕ) : ℝ := 1 / (fkmR1 k) ^ 2

noncomputable def fkmC2 (k : ℕ) : ℝ := 1 / (fkmR2 k) ^ 2

lemma fkm_radii_identities {k : ℕ} (hk : 1 ≤ k) :
    0 < fkmGamma k ∧ fkmGamma k < 1 ∧ (fkmGamma k) ^ 2 = fkmAlpha k ∧
    0 < fkmR1 k ∧ 0 < fkmR2 k ∧
    (fkmR1 k) ^ 2 = (1 + fkmGamma k) / 2 ∧
    (fkmR2 k) ^ 2 = (1 - fkmGamma k) / 2 ∧
    (fkmR1 k) ^ 2 + (fkmR2 k) ^ 2 = 1 ∧
    (fkmR1 k) ^ 2 - (fkmR2 k) ^ 2 = fkmGamma k ∧
    2 * fkmR1 k * fkmR2 k = Real.sqrt (k : ℝ) / Real.sqrt ((k : ℝ) + 1) ∧
    fkmC1 k + fkmC2 k = 4 * ((k : ℝ) + 1) / (k : ℝ) ∧
    fkmC1 k * fkmC2 k = 4 * ((k : ℝ) + 1) / (k : ℝ) := by
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hsq_k1 : (Real.sqrt ((k : ℝ) + 1)) ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt (le_of_lt hk1_pos)
  have hsqrt_gt1 : 1 < Real.sqrt ((k : ℝ) + 1) := by
    have h1 : (1 : ℝ) < (k : ℝ) + 1 := by linarith
    nlinarith [Real.sqrt_nonneg ((k : ℝ) + 1), hsq_k1]
  have hg_pos : 0 < fkmGamma k := by unfold fkmGamma; positivity
  have hg_lt1 : fkmGamma k < 1 := by
    unfold fkmGamma; rw [div_lt_one (by linarith)]; exact hsqrt_gt1
  have hg_sq : (fkmGamma k) ^ 2 = fkmAlpha k := by
    unfold fkmGamma fkmAlpha; rw [div_pow, one_pow, hsq_k1]
  have hr1_pos : 0 < fkmR1 k := Real.sqrt_pos.mpr (by linarith)
  have hr2_pos : 0 < fkmR2 k := Real.sqrt_pos.mpr (by linarith)
  have hr1_sq : (fkmR1 k) ^ 2 = (1 + fkmGamma k) / 2 := Real.sq_sqrt (by linarith)
  have hr2_sq : (fkmR2 k) ^ 2 = (1 - fkmGamma k) / 2 := Real.sq_sqrt (by linarith)
  have hprod : 2 * fkmR1 k * fkmR2 k = Real.sqrt (k : ℝ) / Real.sqrt ((k : ℝ) + 1) := by
    have hlhs_nn : 0 ≤ 2 * fkmR1 k * fkmR2 k := by positivity
    have hrhs_nn : 0 ≤ Real.sqrt (k : ℝ) / Real.sqrt ((k : ℝ) + 1) := by positivity
    have hsq_eq : (2 * fkmR1 k * fkmR2 k) ^ 2 = (Real.sqrt (k : ℝ) / Real.sqrt ((k : ℝ) + 1)) ^ 2 := by
      have h1 : (2 * fkmR1 k * fkmR2 k) ^ 2 = 4 * ((fkmR1 k) ^ 2 * (fkmR2 k) ^ 2) := by ring
      rw [h1, hr1_sq, hr2_sq, div_pow, Real.sq_sqrt (le_of_lt hk_pos), hsq_k1]
      have h2 : 4 * ((1 + fkmGamma k) / 2 * ((1 - fkmGamma k) / 2)) = 1 - (fkmGamma k) ^ 2 := by ring
      rw [h2, hg_sq]; unfold fkmAlpha
      field_simp [ne_of_gt hk1_pos]; ring
    nlinarith [hsq_eq]
  have hr1_sq_ne : (fkmR1 k) ^ 2 ≠ 0 := ne_of_gt (pow_pos hr1_pos 2)
  have hr2_sq_ne : (fkmR2 k) ^ 2 ≠ 0 := ne_of_gt (pow_pos hr2_pos 2)
  have hr12_prod : (fkmR1 k) ^ 2 * (fkmR2 k) ^ 2 = (k : ℝ) / (4 * ((k : ℝ) + 1)) := by
    rw [hr1_sq, hr2_sq]
    have : (1 + fkmGamma k) / 2 * ((1 - fkmGamma k) / 2) = (1 - (fkmGamma k) ^ 2) / 4 := by ring
    rw [this, hg_sq]; unfold fkmAlpha
    field_simp [ne_of_gt hk1_pos]; ring
  have hc_sum : fkmC1 k + fkmC2 k = 4 * ((k : ℝ) + 1) / (k : ℝ) := by
    unfold fkmC1 fkmC2
    have hsum1 : 1 / (fkmR1 k) ^ 2 + 1 / (fkmR2 k) ^ 2 =
        ((fkmR1 k) ^ 2 + (fkmR2 k) ^ 2) / ((fkmR1 k) ^ 2 * (fkmR2 k) ^ 2) := by
      field_simp [hr1_sq_ne, hr2_sq_ne]; ring
    rw [hsum1, show (fkmR1 k) ^ 2 + (fkmR2 k) ^ 2 = 1 by linarith, hr12_prod]
    field_simp [ne_of_gt hk_pos, ne_of_gt hk1_pos]
  have hc_prod : fkmC1 k * fkmC2 k = 4 * ((k : ℝ) + 1) / (k : ℝ) := by
    unfold fkmC1 fkmC2
    have hp1 : (1 / (fkmR1 k) ^ 2) * (1 / (fkmR2 k) ^ 2) =
        1 / ((fkmR1 k) ^ 2 * (fkmR2 k) ^ 2) := by ring
    rw [hp1, hr12_prod]
    field_simp [ne_of_gt hk_pos, ne_of_gt hk1_pos]
  exact ⟨hg_pos, hg_lt1, hg_sq, hr1_pos, hr2_pos, hr1_sq, hr2_sq,
    by linarith, by linarith, hprod, hc_sum, hc_prod⟩

/-- Surjective double-cover parameterization
`Ψ_k(φ, (e₁, e₂)) = (cos φ r₁ e₁ - sin φ r₂ e₂, sin φ r₁ e₁ + cos φ r₂ e₂)`
from `ℝ × StiefelV2 k` onto `M_{1,k}^{2k+2} ⊂ S^{2k+3}`. -/
noncomputable def quarticFKMParam (k : ℕ) (q : ℝ × StiefelV2 k) : Fin (2 * k + 4) → ℝ :=
  fkmJoin k
    (fun i => Real.cos q.1 * fkmR1 k * q.2.1.1 i - Real.sin q.1 * fkmR2 k * q.2.1.2 i)
    (fun i => Real.sin q.1 * fkmR1 k * q.2.1.1 i + Real.cos q.1 * fkmR2 k * q.2.1.2 i)

lemma continuous_quarticFKMParam (k : ℕ) :
    Continuous (quarticFKMParam k) := by
  refine continuous_pi (fun a => ?_)
  unfold quarticFKMParam fkmJoin
  by_cases ha : a.1 < k + 2
  · simp only [ha, ↓reduceDIte]
    let ia : Fin (k + 2) := ⟨a.1, ha⟩
    exact (((Real.continuous_cos.comp continuous_fst).mul continuous_const).mul
      ((continuous_apply ia).comp (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))).sub
      (((Real.continuous_sin.comp continuous_fst).mul continuous_const).mul
      ((continuous_apply ia).comp (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))
  · simp only [ha, ↓reduceDIte]
    let ia : Fin (k + 2) := ⟨a.1 - (k + 2), by omega⟩
    exact (((Real.continuous_sin.comp continuous_fst).mul continuous_const).mul
      ((continuous_apply ia).comp
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))).add
      (((Real.continuous_cos.comp continuous_fst).mul continuous_const).mul
      ((continuous_apply ia).comp
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))

lemma quarticFKMParam_mem {k : ℕ} (hk : 1 ≤ k) (q : ℝ × StiefelV2 k) :
    vecNormSq (quarticFKMParam k q) = 1 ∧ (quarticFKMPhi k).val (quarticFKMParam k q) = 0 := by
  obtain ⟨_, _, hg_sq, _, _, _, _, hr_sum, hr_diff, _, _, _⟩ := fkm_radii_identities hk
  obtain ⟨he1, he2, he12⟩ := q.2.2
  set φ := q.1
  set e₁ := q.2.1.1
  set e₂ := q.2.1.2
  let z : Fin (k + 2) → ℝ := fun i => Real.cos φ * fkmR1 k * e₁ i - Real.sin φ * fkmR2 k * e₂ i
  let w : Fin (k + 2) → ℝ := fun i => Real.sin φ * fkmR1 k * e₁ i + Real.cos φ * fkmR2 k * e₂ i
  have hz_sq : vecNormSq z = (Real.cos φ) ^ 2 * (fkmR1 k) ^ 2 + (Real.sin φ) ^ 2 * (fkmR2 k) ^ 2 := by
    have h1 : vecNormSq z =
        (Real.cos φ * fkmR1 k) ^ 2 * vecNormSq e₁ +
        (Real.sin φ * fkmR2 k) ^ 2 * vecNormSq e₂ -
        2 * (Real.cos φ * fkmR1 k) * (Real.sin φ * fkmR2 k) * vecDot e₁ e₂ := by
      unfold vecNormSq vecDot z
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [h1, he1, he2, he12]; ring
  have hw_sq : vecNormSq w = (Real.sin φ) ^ 2 * (fkmR1 k) ^ 2 + (Real.cos φ) ^ 2 * (fkmR2 k) ^ 2 := by
    have h1 : vecNormSq w =
        (Real.sin φ * fkmR1 k) ^ 2 * vecNormSq e₁ +
        (Real.cos φ * fkmR2 k) ^ 2 * vecNormSq e₂ +
        2 * (Real.sin φ * fkmR1 k) * (Real.cos φ * fkmR2 k) * vecDot e₁ e₂ := by
      unfold vecNormSq vecDot w
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [h1, he1, he2, he12]; ring
  have hzw_dot : 2 * vecDot z w = 2 * Real.cos φ * Real.sin φ * fkmGamma k := by
    have h1 : vecDot z w =
        (Real.cos φ * Real.sin φ * (fkmR1 k) ^ 2) * vecNormSq e₁ -
        (Real.sin φ * Real.cos φ * (fkmR2 k) ^ 2) * vecNormSq e₂ +
        ((Real.cos φ) ^ 2 - (Real.sin φ) ^ 2) * (fkmR1 k * fkmR2 k) * vecDot e₁ e₂ := by
      unfold vecNormSq vecDot z w
      simp only [mul_add, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [h1, he1, he2, he12]; linear_combination 2 * Real.cos φ * Real.sin φ * hr_diff
  have htrig := Real.cos_sq_add_sin_sq φ
  have hx_norm : vecNormSq (quarticFKMParam k q) = 1 := by
    change vecNormSq (fkmJoin k z w) = 1
    rw [vecNormSq_fkmJoin, hz_sq, hw_sq]
    calc ((Real.cos φ) ^ 2 * (fkmR1 k) ^ 2 + (Real.sin φ) ^ 2 * (fkmR2 k) ^ 2) +
          ((Real.sin φ) ^ 2 * (fkmR1 k) ^ 2 + (Real.cos φ) ^ 2 * (fkmR2 k) ^ 2)
        = ((Real.cos φ) ^ 2 + (Real.sin φ) ^ 2) * ((fkmR1 k) ^ 2 + (fkmR2 k) ^ 2) := by ring
      _ = 1 := by rw [htrig, hr_sum]; ring
  refine ⟨hx_norm, ?_⟩
  rw [quarticFKMPhi_val, hx_norm]
  change fkmAlpha k * 1 ^ 2 - ((vecNormSq (fkmLeft k (fkmJoin k z w)) -
      vecNormSq (fkmRight k (fkmJoin k z w))) ^ 2 +
    (2 * vecDot (fkmLeft k (fkmJoin k z w)) (fkmRight k (fkmJoin k z w))) ^ 2) = 0
  rw [fkmLeft_join, fkmRight_join, hz_sq, hw_sq, hzw_dot]
  have hdiff_zw : ((Real.cos φ) ^ 2 * (fkmR1 k) ^ 2 + (Real.sin φ) ^ 2 * (fkmR2 k) ^ 2) -
      ((Real.sin φ) ^ 2 * (fkmR1 k) ^ 2 + (Real.cos φ) ^ 2 * (fkmR2 k) ^ 2) =
      ((Real.cos φ) ^ 2 - (Real.sin φ) ^ 2) * fkmGamma k := by
    linear_combination ((Real.cos φ) ^ 2 - (Real.sin φ) ^ 2) * hr_diff
  rw [hdiff_zw, ← hg_sq]
  calc (fkmGamma k) ^ 2 * 1 ^ 2 -
        ((((Real.cos φ) ^ 2 - (Real.sin φ) ^ 2) * fkmGamma k) ^ 2 +
          (2 * Real.cos φ * Real.sin φ * fkmGamma k) ^ 2)
      = (fkmGamma k) ^ 2 * (1 - ((Real.cos φ) ^ 2 + (Real.sin φ) ^ 2) ^ 2) := by ring
    _ = 0 := by rw [htrig]; ring

/-- Surjectivity of `quarticFKMParam k` onto `{x ∈ S^{2k+3} | Φ_k(x) = 0}` for all `k ≥ 1`. -/
theorem exists_quarticFKMParam_eq {k : ℕ} (hk : 1 ≤ k)
    {x : Fin (2 * k + 4) → ℝ} (hx1 : vecNormSq x = 1) (hx0 : (quarticFKMPhi k).val x = 0) :
    ∃ q : ℝ × StiefelV2 k, quarticFKMParam k q = x := by
  obtain ⟨hg_pos, _, hg_sq, hr1_pos, hr2_pos, hr1_sq, hr2_sq, _, _, _, _, _⟩ :=
    fkm_radii_identities hk
  have hg_ne : fkmGamma k ≠ 0 := ne_of_gt hg_pos
  have hr1_ne : fkmR1 k ≠ 0 := ne_of_gt hr1_pos
  have hr2_ne : fkmR2 k ≠ 0 := ne_of_gt hr2_pos
  let z := fkmLeft k x
  let w := fkmRight k x
  have hzw_sum : vecNormSq z + vecNormSq w = 1 := by
    rw [← vecNormSq_fkm_split]; exact hx1
  let q₀ := vecNormSq z - vecNormSq w
  let q₁ := 2 * vecDot z w
  have hq_circle : q₀ ^ 2 + q₁ ^ 2 = (fkmGamma k) ^ 2 := by
    rw [quarticFKMPhi_val, hx1, ← hg_sq] at hx0
    dsimp [q₀, q₁, z, w] at *; linarith
  let u : UnitSphere 1 := ⟨![q₀ / fkmGamma k, q₁ / fkmGamma k], by
    unfold vecNormSq; rw [Fin.sum_univ_two]; dsimp
    field_simp [hg_ne]; linarith [hq_circle]⟩
  obtain ⟨ψ, _, hψ⟩ := exists_circleParam_eq u
  have hcψ : Real.cos ψ = q₀ / fkmGamma k := congrFun (congrArg Subtype.val hψ) 0
  have hsψ : Real.sin ψ = q₁ / fkmGamma k := congrFun (congrArg Subtype.val hψ) 1
  let φ : ℝ := ψ / 2
  have h2φ : ψ = 2 * φ := by dsimp [φ]; ring
  have hq0_eq : q₀ = ((Real.cos φ) ^ 2 - (Real.sin φ) ^ 2) * fkmGamma k := by
    have h := (eq_div_iff hg_ne).mp hcψ
    rw [h2φ, Real.cos_two_mul'] at h; linarith
  have hq1_eq : q₁ = 2 * Real.sin φ * Real.cos φ * fkmGamma k := by
    have h := (eq_div_iff hg_ne).mp hsψ
    rw [h2φ, Real.sin_two_mul] at h; linarith
  have htrig := Real.cos_sq_add_sin_sq φ
  let u₁ : Fin (k + 2) → ℝ := fun i => Real.cos φ * z i + Real.sin φ * w i
  let u₂ : Fin (k + 2) → ℝ := fun i => -Real.sin φ * z i + Real.cos φ * w i
  have hz_val : vecNormSq z = (1 + q₀) / 2 := by dsimp [q₀]; linarith
  have hw_val : vecNormSq w = (1 - q₀) / 2 := by dsimp [q₀]; linarith
  have hzw_val : vecDot z w = q₁ / 2 := by dsimp [q₁]; linarith
  have hu1_sq : vecNormSq u₁ = (fkmR1 k) ^ 2 := by
    have h1 : vecNormSq u₁ =
        (Real.cos φ) ^ 2 * vecNormSq z + (Real.sin φ) ^ 2 * vecNormSq w +
          2 * Real.cos φ * Real.sin φ * vecDot z w := by
      unfold vecNormSq vecDot u₁
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [h1, hz_val, hw_val, hzw_val, hq0_eq, hq1_eq, hr1_sq]
    calc (Real.cos φ) ^ 2 * ((1 + ((Real.cos φ) ^ 2 - (Real.sin φ) ^ 2) * fkmGamma k) / 2) +
          (Real.sin φ) ^ 2 * ((1 - ((Real.cos φ) ^ 2 - (Real.sin φ) ^ 2) * fkmGamma k) / 2) +
          2 * Real.cos φ * Real.sin φ * (2 * Real.sin φ * Real.cos φ * fkmGamma k / 2)
        = (((Real.cos φ) ^ 2 + (Real.sin φ) ^ 2) +
            ((Real.cos φ) ^ 2 + (Real.sin φ) ^ 2) ^ 2 * fkmGamma k) / 2 := by ring
      _ = (1 + fkmGamma k) / 2 := by rw [htrig]; ring
  have hu2_sq : vecNormSq u₂ = (fkmR2 k) ^ 2 := by
    have h1 : vecNormSq u₂ =
        (Real.sin φ) ^ 2 * vecNormSq z + (Real.cos φ) ^ 2 * vecNormSq w -
          2 * Real.cos φ * Real.sin φ * vecDot z w := by
      unfold vecNormSq vecDot u₂
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [h1, hz_val, hw_val, hzw_val, hq0_eq, hq1_eq, hr2_sq]
    calc (Real.sin φ) ^ 2 * ((1 + ((Real.cos φ) ^ 2 - (Real.sin φ) ^ 2) * fkmGamma k) / 2) +
          (Real.cos φ) ^ 2 * ((1 - ((Real.cos φ) ^ 2 - (Real.sin φ) ^ 2) * fkmGamma k) / 2) -
          2 * Real.cos φ * Real.sin φ * (2 * Real.sin φ * Real.cos φ * fkmGamma k / 2)
        = (((Real.cos φ) ^ 2 + (Real.sin φ) ^ 2) -
            ((Real.cos φ) ^ 2 + (Real.sin φ) ^ 2) ^ 2 * fkmGamma k) / 2 := by ring
      _ = (1 - fkmGamma k) / 2 := by rw [htrig]; ring
  have hu12_dot : vecDot u₁ u₂ = 0 := by
    have h1 : vecDot u₁ u₂ =
        -(Real.cos φ * Real.sin φ) * vecNormSq z +
        (Real.cos φ * Real.sin φ) * vecNormSq w +
        ((Real.cos φ) ^ 2 - (Real.sin φ) ^ 2) * vecDot z w := by
      unfold vecNormSq vecDot u₁ u₂
      simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [h1, hz_val, hw_val, hzw_val, hq0_eq, hq1_eq]; ring
  let p : StiefelV2 k := ⟨((fun i => u₁ i / fkmR1 k), (fun i => u₂ i / fkmR2 k)), by
    have hn1 : vecNormSq (fun i => u₁ i / fkmR1 k) = 1 := by
      have : vecNormSq (fun i => u₁ i / fkmR1 k) = (1 / (fkmR1 k) ^ 2) * vecNormSq u₁ := by
        unfold vecNormSq; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      rw [this, hu1_sq, one_div_mul_cancel (pow_ne_zero 2 hr1_ne)]
    have hn2 : vecNormSq (fun i => u₂ i / fkmR2 k) = 1 := by
      have : vecNormSq (fun i => u₂ i / fkmR2 k) = (1 / (fkmR2 k) ^ 2) * vecNormSq u₂ := by
        unfold vecNormSq; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      rw [this, hu2_sq, one_div_mul_cancel (pow_ne_zero 2 hr2_ne)]
    have hd12 : vecDot (fun i => u₁ i / fkmR1 k) (fun i => u₂ i / fkmR2 k) = 0 := by
      have : vecDot (fun i => u₁ i / fkmR1 k) (fun i => u₂ i / fkmR2 k) =
          (1 / (fkmR1 k * fkmR2 k)) * vecDot u₁ u₂ := by
        unfold vecDot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      rw [this, hu12_dot, mul_zero]
    exact ⟨hn1, hn2, hd12⟩⟩
  refine ⟨(φ, p), ?_⟩
  have hrec_z : (fun i => Real.cos φ * fkmR1 k * p.1.1 i - Real.sin φ * fkmR2 k * p.1.2 i) = z := by
    funext i; dsimp [p, u₁, u₂]
    have h1 : Real.cos φ * fkmR1 k * ((Real.cos φ * z i + Real.sin φ * w i) / fkmR1 k) -
        Real.sin φ * fkmR2 k * ((-Real.sin φ * z i + Real.cos φ * w i) / fkmR2 k) =
        ((Real.cos φ) ^ 2 + (Real.sin φ) ^ 2) * z i := by
      field_simp [hr1_ne, hr2_ne]; ring
    rw [h1, htrig, one_mul]
  have hrec_w : (fun i => Real.sin φ * fkmR1 k * p.1.1 i + Real.cos φ * fkmR2 k * p.1.2 i) = w := by
    funext i; dsimp [p, u₁, u₂]
    have h1 : Real.sin φ * fkmR1 k * ((Real.cos φ * z i + Real.sin φ * w i) / fkmR1 k) +
        Real.cos φ * fkmR2 k * ((-Real.sin φ * z i + Real.cos φ * w i) / fkmR2 k) =
        ((Real.cos φ) ^ 2 + (Real.sin φ) ^ 2) * w i := by
      field_simp [hr1_ne, hr2_ne]; ring
    rw [h1, htrig, one_mul]
  unfold quarticFKMParam; dsimp
  rw [hrec_z, hrec_w]
  exact fkmJoin_left_right k x

/-- Connectedness of `M_{1,k}^{2k+2} = {x ∈ S^{2k+3} | Φ_k(x) = 0}` for all `k ≥ 1`. -/
theorem isConnected_quarticFKMCarrierSet {k : ℕ} (hk : 1 ≤ k) :
    IsConnected {x : Fin (2 * k + 4) → ℝ | vecNormSq x = 1 ∧ (quarticFKMPhi k).val x = 0} := by
  let b := quarticFKMParam k (0, stiefelBaseFrame k)
  refine isConnected_of_continuous_path_to_base (b := b)
    (quarticFKMParam_mem hk (0, stiefelBaseFrame k)) (fun x ⟨hx1, hx0⟩ => ?_)
  obtain ⟨⟨φ, p⟩, hxp⟩ := exists_quarticFKMParam_eq hk hx1 hx0
  obtain ⟨_, ⟨γ, hγ_c, hγ0, hγ1⟩⟩ := exists_orth_frame_and_path_stiefelV2 hk p
  let Γ : ℝ → Fin (2 * k + 4) → ℝ := fun t => quarticFKMParam k ((1 - t) * φ, γ t)
  have hΓ_c : Continuous Γ :=
    (continuous_quarticFKMParam k).comp
      (((continuous_const.sub continuous_id).mul continuous_const).prodMk hγ_c)
  refine ⟨Γ, hΓ_c, fun t => quarticFKMParam_mem hk _, ?_, ?_⟩
  · dsimp [Γ]; rw [sub_zero, one_mul, hγ0, hxp]
  · dsimp [Γ, b]; rw [sub_self, zero_mul, hγ1]

private lemma sq_hess_trace_and_quad {d : ℕ} (F : TwiceDiffAmbientFunction d)
    (x v : Fin d → ℝ) :
    (∑ a : Fin d, (TwiceDiffAmbientFunction.sq F).hess x a a) =
      2 * vecNormSq (F.grad x) + 2 * F.val x * (∑ a : Fin d, F.hess x a a) ∧
    (∑ a : Fin d, ∑ b : Fin d, v a * (TwiceDiffAmbientFunction.sq F).hess x a b * v b) =
      2 * (vecDot (F.grad x) v) ^ 2 +
        2 * F.val x * (∑ a : Fin d, ∑ b : Fin d, v a * F.hess x a b * v b) := by
  constructor
  · dsimp [TwiceDiffAmbientFunction.sq]; unfold vecNormSq
    have hp : ∀ a : Fin d,
        2 * (F.grad x a * F.grad x a + F.val x * F.hess x a a) =
          2 * (F.grad x a) ^ 2 + (2 * F.val x) * F.hess x a a := fun _ => by ring
    simp_rw [hp, Finset.sum_add_distrib, ← Finset.mul_sum]
  · dsimp [TwiceDiffAmbientFunction.sq]; unfold vecDot
    have h1 : ∀ a b : Fin d,
        v a * (2 * (F.grad x a * F.grad x b + F.val x * F.hess x a b)) * v b =
          2 * ((F.grad x a * v a) * (F.grad x b * v b)) +
          (2 * F.val x) * (v a * F.hess x a b * v b) := fun _ _ => by ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 2
    rw [sq, Finset.sum_mul]

/-- **Pointwise Regularity and Exact Minimality (`H ≡ 0`) of `quarticFKMPhi k` (`k ≥ 1`)**. -/
theorem quarticFKMPhi_regular_and_minimal {k : ℕ} (hk : 1 ≤ k)
    (x : Fin (2 * k + 4) → ℝ) (hx1 : vecNormSq x = 1) (hx0 : (quarticFKMPhi k).val x = 0) :
    vecDot ((quarticFKMPhi k).grad x) x = 0 ∧
    vecNormSq (sphereGradientVec (quarticFKMPhi k) x) =
      16 * (k : ℝ) / ((k : ℝ) + 1) ^ 2 ∧
    0 < vecNormSq (sphereGradientVec (quarticFKMPhi k) x) ∧
    scaledMeanCurvatureExpr (quarticFKMPhi k) x = 0 := by
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  set α := fkmAlpha k
  set z := fkmLeft k x
  set w := fkmRight k x
  have hzw_sum : vecNormSq z + vecNormSq w = 1 := by
    rw [← vecNormSq_fkm_split]; exact hx1
  set q₀ := (fkmQ0 k).val x
  set q₁ := (fkmQ1 k).val x
  have hR_val : (fkmR k).val x = 1 := (fkmR_val_grad k x).1.trans hx1
  have hq0_def : q₀ = vecNormSq z - vecNormSq w := (fkmQ0_val_grad k x).1
  have hq1_def : q₁ = 2 * vecDot z w := (fkmQ1_val_grad k x).1
  have hq_sum : q₀ ^ 2 + q₁ ^ 2 = α := by
    have h := hx0
    change α * ((fkmR k).val x) ^ 2 - (q₀ ^ 2 + q₁ ^ 2) = 0 at h
    rw [hR_val] at h; linarith
  let G0 := (fkmQ0 k).grad x
  let G1 := (fkmQ1 k).grad x
  have hG0_eq : G0 = fkmJoin k (fun i => 2 * z i) (fun i => -2 * w i) := (fkmQ0_val_grad k x).2
  have hG1_eq : G1 = fkmJoin k (fun i => 2 * w i) (fun i => 2 * z i) := (fkmQ1_val_grad k x).2
  have hx_join : x = fkmJoin k z w := (fkmJoin_left_right k x).symm
  have hG0_norm : vecNormSq G0 = 4 := by
    rw [hG0_eq, vecNormSq_fkmJoin]
    have h1 : vecNormSq (fun i => 2 * z i) = 4 * vecNormSq z := by
      unfold vecNormSq; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
    have h2 : vecNormSq (fun i => -2 * w i) = 4 * vecNormSq w := by
      unfold vecNormSq; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [h1, h2]; linarith
  have hG1_norm : vecNormSq G1 = 4 := by
    rw [hG1_eq, vecNormSq_fkmJoin]
    have h1 : vecNormSq (fun i => 2 * w i) = 4 * vecNormSq w := by
      unfold vecNormSq; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
    have h2 : vecNormSq (fun i => 2 * z i) = 4 * vecNormSq z := by
      unfold vecNormSq; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [h1, h2]; linarith
  have hG01_dot : vecDot G0 G1 = 0 := by
    rw [hG0_eq, hG1_eq, vecDot_fkmJoin]
    unfold vecDot; rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero (fun _ _ => by ring)
  have hG0x_dot : vecDot G0 x = 2 * q₀ := by
    rw [hG0_eq, hx_join, vecDot_fkmJoin, hq0_def]
    unfold vecDot vecNormSq
    simp only [mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hG1x_dot : vecDot G1 x = 2 * q₁ := by
    rw [hG1_eq, hx_join, vecDot_fkmJoin, hq1_def]
    unfold vecDot
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hgrad_Phi : ∀ a : Fin (2 * k + 4),
      (quarticFKMPhi k).grad x a = 4 * α * x a - 2 * q₀ * G0 a - 2 * q₁ * G1 a := by
    intro a
    change α * (2 * (fkmR k).val x * (fkmR k).grad x a) -
      (2 * q₀ * G0 a + 2 * q₁ * G1 a) = _
    rw [hR_val, (fkmR_val_grad k x).2 a]; ring
  have hdot_x : vecDot ((quarticFKMPhi k).grad x) x = 0 := by
    have h1 : vecDot ((quarticFKMPhi k).grad x) x =
        4 * α * vecNormSq x - 2 * q₀ * vecDot G0 x - 2 * q₁ * vecDot G1 x := by
      unfold vecDot vecNormSq
      simp only [hgrad_Phi, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [h1, hx1, hG0x_dot, hG1x_dot]; linarith [hq_sum]
  have hsGrad_eq : sphereGradientVec (quarticFKMPhi k) x = (quarticFKMPhi k).grad x := by
    funext a; unfold sphereGradientVec
    have hd : (∑ j : Fin (2 * k + 4), (quarticFKMPhi k).grad x j * x j) = 0 := hdot_x
    rw [hd, zero_mul, sub_zero]
  have hgrad_norm : vecNormSq ((quarticFKMPhi k).grad x) = 16 * α * (1 - α) := by
    have h1 : vecNormSq ((quarticFKMPhi k).grad x) =
        16 * α ^ 2 * vecNormSq x + 4 * q₀ ^ 2 * vecNormSq G0 + 4 * q₁ ^ 2 * vecNormSq G1 -
          16 * α * q₀ * vecDot G0 x - 16 * α * q₁ * vecDot G1 x +
          8 * q₀ * q₁ * vecDot G0 G1 := by
      unfold vecNormSq vecDot
      simp only [hgrad_Phi, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [h1, hx1, hG0_norm, hG1_norm, hG0x_dot, hG1x_dot, hG01_dot]
    linear_combination (16 - 32 * α) * hq_sum
  have hα_val : 16 * α * (1 - α) = 16 * (k : ℝ) / ((k : ℝ) + 1) ^ 2 := by
    dsimp [α]; unfold fkmAlpha
    field_simp [ne_of_gt hk1_pos]; ring
  have hsGrad_norm : vecNormSq (sphereGradientVec (quarticFKMPhi k) x) =
      16 * (k : ℝ) / ((k : ℝ) + 1) ^ 2 := by
    rw [hsGrad_eq, hgrad_norm, hα_val]
  have hsGrad_pos : 0 < vecNormSq (sphereGradientVec (quarticFKMPhi k) x) := by
    rw [hsGrad_norm]; positivity
  -- Exact Hessian trace and quadratic forms for `scaledMeanCurvatureExpr = 0`:
  have htr_R : (∑ a : Fin (2 * k + 4), (fkmR k).hess x a a) = 4 * (k : ℝ) + 8 := by
    dsimp [fkmR, symmQuadAmbientFunction]
    simp only [↓reduceIte, mul_one, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    push_cast; ring
  have htr_Q0 : (∑ a : Fin (2 * k + 4), (fkmQ0 k).hess x a a) = 0 := by
    dsimp [fkmQ0, symmQuadAmbientFunction]
    simp only [↓reduceIte]
    rw [fkm_sum_split k]
    have hl : (∑ i : Fin (k + 2), 2 * (if (fkmLeftIdx k i).1 < k + 2 then (1 : ℝ) else -1)) =
        2 * ((k + 2 : ℕ) : ℝ) := by
      have : ∀ i : Fin (k + 2), 2 * (if (fkmLeftIdx k i).1 < k + 2 then (1 : ℝ) else -1) = 2 :=
        fun i => by unfold fkmLeftIdx; simp [i.2]
      simp_rw [this, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    have hr : (∑ i : Fin (k + 2), 2 * (if (fkmRightIdx k i).1 < k + 2 then (1 : ℝ) else -1)) =
        -2 * ((k + 2 : ℕ) : ℝ) := by
      have : ∀ i : Fin (k + 2), 2 * (if (fkmRightIdx k i).1 < k + 2 then (1 : ℝ) else -1) = -2 :=
        fun i => by
          have h : ¬ (fkmRightIdx k i).1 < k + 2 := by unfold fkmRightIdx; dsimp; omega
          rw [ite_eq_right h]; norm_num
      simp_rw [this, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    rw [hl, hr]; ring
  have htr_Q1 : (∑ a : Fin (2 * k + 4), (fkmQ1 k).hess x a a) = 0 := by
    dsimp [fkmQ1, symmQuadAmbientFunction]
    exact Finset.sum_eq_zero (fun a _ => by simp [(fkmFlipIdx_ne_self k a).symm])
  have hGR_norm : vecNormSq ((fkmR k).grad x) = 4 := by
    have : vecNormSq ((fkmR k).grad x) = 4 * vecNormSq x := by
      unfold vecNormSq; simp_rw [(fkmR_val_grad k x).2]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [this, hx1]; ring
  have htr_Phi : (∑ a : Fin (2 * k + 4), (quarticFKMPhi k).hess x a a) =
      α * (8 * (k : ℝ) + 24) - 16 := by
    have h1 : (∑ a : Fin (2 * k + 4), (quarticFKMPhi k).hess x a a) =
        α * (∑ a, (TwiceDiffAmbientFunction.sq (fkmR k)).hess x a a) -
        ((∑ a, (TwiceDiffAmbientFunction.sq (fkmQ0 k)).hess x a a) +
         (∑ a, (TwiceDiffAmbientFunction.sq (fkmQ1 k)).hess x a a)) := by
      change (∑ a, (α * (TwiceDiffAmbientFunction.sq (fkmR k)).hess x a a -
        ((TwiceDiffAmbientFunction.sq (fkmQ0 k)).hess x a a +
         (TwiceDiffAmbientFunction.sq (fkmQ1 k)).hess x a a))) = _
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h1, (sq_hess_trace_and_quad (fkmR k) x x).1,
      (sq_hess_trace_and_quad (fkmQ0 k) x x).1,
      (sq_hess_trace_and_quad (fkmQ1 k) x x).1,
      hGR_norm, hR_val, htr_R, hG0_norm, htr_Q0, hG1_norm, htr_Q1]
    ring
  have hsym_quad : ∀ (A : Fin (2 * k + 4) → Fin (2 * k + 4) → ℝ)
      (hAs : ∀ a b, A a b = A b a) (v : Fin (2 * k + 4) → ℝ),
      (∑ a, ∑ b, v a * (symmQuadAmbientFunction A hAs).hess x a b * v b) =
        2 * (symmQuadAmbientFunction A hAs).val v := by
    intro A hAs v; dsimp [symmQuadAmbientFunction]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun a _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun b _ => by ring))
  have hquad_Phi : ∀ v : Fin (2 * k + 4) → ℝ,
      (∑ a, ∑ b, v a * (quarticFKMPhi k).hess x a b * v b) =
        α * (2 * (vecDot ((fkmR k).grad x) v) ^ 2 + 4 * (fkmR k).val x * (fkmR k).val v) -
        (2 * (vecDot G0 v) ^ 2 + 4 * q₀ * (fkmQ0 k).val v +
         2 * (vecDot G1 v) ^ 2 + 4 * q₁ * (fkmQ1 k).val v) := by
    intro v
    have h1 : (∑ a, ∑ b, v a * (quarticFKMPhi k).hess x a b * v b) =
        α * (∑ a, ∑ b, v a * (TwiceDiffAmbientFunction.sq (fkmR k)).hess x a b * v b) -
        ((∑ a, ∑ b, v a * (TwiceDiffAmbientFunction.sq (fkmQ0 k)).hess x a b * v b) +
         (∑ a, ∑ b, v a * (TwiceDiffAmbientFunction.sq (fkmQ1 k)).hess x a b * v b)) := by
      have hp : ∀ a b : Fin (2 * k + 4),
          v a * (quarticFKMPhi k).hess x a b * v b =
            α * (v a * (TwiceDiffAmbientFunction.sq (fkmR k)).hess x a b * v b) -
            (v a * (TwiceDiffAmbientFunction.sq (fkmQ0 k)).hess x a b * v b +
             v a * (TwiceDiffAmbientFunction.sq (fkmQ1 k)).hess x a b * v b) :=
        fun a b => by change v a * (α * _ - (_ + _)) * v b = _; ring
      simp_rw [hp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h1, (sq_hess_trace_and_quad (fkmR k) x v).2,
      (sq_hess_trace_and_quad (fkmQ0 k) x v).2,
      (sq_hess_trace_and_quad (fkmQ1 k) x v).2]
    have hqR : (∑ a, ∑ b, v a * (fkmR k).hess x a b * v b) = 2 * (fkmR k).val v := hsym_quad _ _ v
    have hqQ0 : (∑ a, ∑ b, v a * (fkmQ0 k).hess x a b * v b) = 2 * (fkmQ0 k).val v := hsym_quad _ _ v
    have hqQ1 : (∑ a, ∑ b, v a * (fkmQ1 k).hess x a b * v b) = 2 * (fkmQ1 k).val v := hsym_quad _ _ v
    rw [hqR, hqQ0, hqQ1]
    dsimp [G0, G1, q₀, q₁]; ring
  have hGRx_dot : vecDot ((fkmR k).grad x) x = 2 := by
    have : vecDot ((fkmR k).grad x) x = 2 * vecNormSq x := by
      unfold vecDot vecNormSq; simp_rw [(fkmR_val_grad k x).2]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [this, hx1]; ring
  have hquad_x : (∑ a, ∑ b, x a * (quarticFKMPhi k).hess x a b * x b) = 0 := by
    rw [hquad_Phi x, hGRx_dot, hR_val, hG0x_dot, hG1x_dot]
    dsimp [q₀, q₁]; linear_combination (-12) * hq_sum
  -- Evaluate `D²Φ(x)(g, g)` for `g = (quarticFKMPhi k).grad x`:
  set g := (quarticFKMPhi k).grad x
  have hGRg_dot : vecDot ((fkmR k).grad x) g = 0 := by
    have : vecDot ((fkmR k).grad x) g = 2 * vecDot g x := by
      unfold vecDot; simp_rw [(fkmR_val_grad k x).2]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [this, hdot_x, mul_zero]
  have hG0g_dot : vecDot G0 g = -8 * (1 - α) * q₀ := by
    have : vecDot G0 g = 4 * α * vecDot G0 x - 2 * q₀ * vecNormSq G0 - 2 * q₁ * vecDot G0 G1 := by
      unfold vecDot vecNormSq; simp only [hgrad_Phi, mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [this, hG0x_dot, hG0_norm, hG01_dot]; ring
  have hG1g_dot : vecDot G1 g = -8 * (1 - α) * q₁ := by
    have : vecDot G1 g = 4 * α * vecDot G1 x - 2 * q₀ * vecDot G0 G1 - 2 * q₁ * vecNormSq G1 := by
      unfold vecDot vecNormSq; simp only [hgrad_Phi, mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [this, hG1x_dot, hG01_dot, hG1_norm]; ring
  have hg_LR : fkmLeft k g = (fun i => 4 * (α - q₀) * z i - 4 * q₁ * w i) ∧
      fkmRight k g = (fun i => 4 * (α + q₀) * w i - 4 * q₁ * z i) := by
    constructor
    · funext i; unfold fkmLeft; rw [hgrad_Phi]; simp [hx_join, hG0_eq, hG1_eq]; ring
    · funext i; unfold fkmRight; rw [hgrad_Phi]; simp [hx_join, hG0_eq, hG1_eq]; ring
  have hz_val : vecNormSq z = (1 + q₀) / 2 := by linarith
  have hw_val : vecNormSq w = (1 - q₀) / 2 := by linarith
  have hzw_val : vecDot z w = q₁ / 2 := by linarith
  have hQ0_g : (fkmQ0 k).val g = -16 * α * (1 - α) * q₀ := by
    rw [(fkmQ0_val_grad k g).1, hg_LR.1, hg_LR.2]
    have hL : vecNormSq (fun i => 4 * (α - q₀) * z i - 4 * q₁ * w i) =
        16 * (α - q₀) ^ 2 * vecNormSq z + 16 * q₁ ^ 2 * vecNormSq w -
          32 * (α - q₀) * q₁ * vecDot z w := by
      unfold vecNormSq vecDot
      simp only [mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    have hR : vecNormSq (fun i => 4 * (α + q₀) * w i - 4 * q₁ * z i) =
        16 * (α + q₀) ^ 2 * vecNormSq w + 16 * q₁ ^ 2 * vecNormSq z -
          32 * (α + q₀) * q₁ * vecDot z w := by
      unfold vecNormSq vecDot
      simp only [mul_add, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hL, hR, hz_val, hw_val, hzw_val]
    linear_combination (16 * q₀) * hq_sum
  have hQ1_g : (fkmQ1 k).val g = -16 * α * (1 - α) * q₁ := by
    rw [(fkmQ1_val_grad k g).1, hg_LR.1, hg_LR.2]
    have hLR : vecDot (fun i => 4 * (α - q₀) * z i - 4 * q₁ * w i)
          (fun i => 4 * (α + q₀) * w i - 4 * q₁ * z i) =
        -16 * (α - q₀) * q₁ * vecNormSq z - 16 * (α + q₀) * q₁ * vecNormSq w +
          16 * ((α - q₀) * (α + q₀) + q₁ ^ 2) * vecDot z w := by
      unfold vecNormSq vecDot
      simp only [mul_add, mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hLR, hz_val, hw_val, hzw_val]
    linear_combination (16 * q₁) * hq_sum
  have hquad_g : (∑ a, ∑ b, g a * (quarticFKMPhi k).hess x a b * g b) =
      (16 * α - 8) * vecNormSq g := by
    rw [hquad_Phi g, hGRg_dot, hR_val, (fkmR_val_grad k g).1, hG0g_dot, hG1g_dot,
      hQ0_g, hQ1_g, hgrad_norm]
    linear_combination (-128 * (1 - α) ^ 2 + 64 * α * (1 - α)) * hq_sum
  have hquad_nu :
      (∑ a, ∑ b,
        sphereUnitNormalVec (quarticFKMPhi k) x a * (quarticFKMPhi k).hess x a b *
          sphereUnitNormalVec (quarticFKMPhi k) x b) = 16 * α - 8 := by
    unfold sphereUnitNormalVec
    rw [hsGrad_eq]
    set wn := Real.sqrt (vecNormSq g)
    have hwn_sq : wn ^ 2 = vecNormSq g := Real.sq_sqrt (by rw [← hsGrad_eq]; exact le_of_lt hsGrad_pos)
    have hwn0 : wn ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by rw [← hsGrad_eq]; exact hsGrad_pos))
    have hpull : (∑ a, ∑ b, (g a / wn) * (quarticFKMPhi k).hess x a b * (g b / wn)) =
        (1 / wn ^ 2) * ∑ a, ∑ b, g a * (quarticFKMPhi k).hess x a b * g b := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun a _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun b _ => by ring))
    rw [hpull, hquad_g, ← hwn_sq]
    field_simp [hwn0]
  refine ⟨hdot_x, hsGrad_norm, hsGrad_pos, ?_⟩
  unfold scaledMeanCurvatureExpr
  have hdot_sum : (∑ i : Fin (2 * k + 4), (quarticFKMPhi k).grad x i * x i) = 0 := hdot_x
  rw [htr_Phi, hquad_x, hquad_nu, hdot_sum]
  dsimp [α]; unfold fkmAlpha
  field_simp [ne_of_gt hk1_pos]; ring

/-- **The Infinite Quartic `(1, k)` Ferus–Karcher–Münzner Minimal Hypersurface Family**
`M_{1,k}^{2k+2} ⊂ S^{2k+3}` (`k ≥ 1`) as an unconditional `EmbeddedMinimalSphereHypersurface (2 * k + 2)`. -/
noncomputable def quarticFKM1k (k : ℕ) (hk : 1 ≤ k) :
    EmbeddedMinimalSphereHypersurface (2 * k + 2) where
  Phi := quarticFKMPhi k
  hDim := by omega
  hConnected := isConnected_quarticFKMCarrierSet hk
  hRegular := fun x hx1 hx0 => (quarticFKMPhi_regular_and_minimal hk x hx1 hx0).2.2.1
  hMinimal := fun x hx1 hx0 => (quarticFKMPhi_regular_and_minimal hk x hx1 hx0).2.2.2

private lemma s4_hd_add {f g : ℝ → ℝ} {f' g' t₀ : ℝ}
    (hf : HasDerivAt f f' t₀) (hg : HasDerivAt g g' t₀) :
    HasDerivAt (fun t => f t + g t) (f' + g') t₀ :=
  hf.add hg

private lemma s4_hd_mul {f g : ℝ → ℝ} {f' g' t₀ : ℝ}
    (hf : HasDerivAt f f' t₀) (hg : HasDerivAt g g' t₀) :
    HasDerivAt (fun t => f t * g t) (f' * g t₀ + f t₀ * g') t₀ :=
  hf.mul hg

private lemma s4_hd_finset_sum {ι : Type*} (s : Finset ι)
    {F : ι → ℝ → ℝ} {F' : ι → ℝ} {t₀ : ℝ}
    (h : ∀ i ∈ s, HasDerivAt (F i) (F' i) t₀) :
    HasDerivAt (fun t => ∑ i ∈ s, F i t) (∑ i ∈ s, F' i) t₀ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using (hasDerivAt_const t₀ (0 : ℝ))
  | @insert a s' ha ih =>
      have h1 := h a (Finset.mem_insert_self a s')
      have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
      simpa only [Finset.sum_insert ha] using s4_hd_add h1 h2

/-- Ambient linear coordinate combination `x ↦ ∑_a c_a x_a` on `ℝ^d` as a `TwiceDiffAmbientFunction d`. -/
def ambientLinearFunction {d : ℕ} (c : Fin d → ℝ) : TwiceDiffAmbientFunction d where
  val := fun x => ∑ a : Fin d, c a * x a
  grad := fun _ a => c a
  hess := fun _ _ _ => 0
  grad_continuous := continuous_const
  hess_continuous := continuous_const
  hess_symm := fun _ _ _ => rfl
  hasDerivAt_val := fun x v => by
    have hterm : ∀ a : Fin d, HasDerivAt (fun t : ℝ => c a * (x a + t * v a)) (c a * v a) 0 := by
      intro a
      have hlin : HasDerivAt (fun t : ℝ => x a + t * v a) (v a) 0 :=
        (s4_hd_add (hasDerivAt_const (0 : ℝ) (x a))
          (s4_hd_mul (hasDerivAt_id' (0 : ℝ)) (hasDerivAt_const (0 : ℝ) (v a)))).congr_deriv (by ring)
      exact (s4_hd_mul (hasDerivAt_const (0 : ℝ) (c a)) hlin).congr_deriv (by ring)
    exact s4_hd_finset_sum Finset.univ (fun a _ => hterm a)
  hasDerivAt_grad := fun _ _ a => by
    simp only [zero_mul, Finset.sum_const_zero]
    exact hasDerivAt_const (0 : ℝ) (c a)

end TruthMines.Results.YauMinimalHypersurfaceEigenvalue

end
