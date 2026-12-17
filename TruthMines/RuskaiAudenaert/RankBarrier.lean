import TruthMines.RuskaiAudenaert.UniversalChoi
import TruthMines.RuskaiAudenaert.Decomposition

/-!
# Rank-overlap and mixture-size barriers for Choi-rank-only decompositions

For any input dimension `m ≥ 1`, Choi rank `r ≥ 1`, and overlap parameter `k ≤ r`
satisfying the dimension budget `2 * k * r - k * k + 1 ≤ m * m`, the universal
`k`-star-rigid channel `P = Vᴴ * V : Choi m (m * r)` of rank `r` forces every
normalized PSD channel `X` dominated by `P` to factor as `X = Vᴴ * Q * V` where
`Q : Mat (Fin r)` agrees with the identity on the first `k` rows and columns.

Consequently:
- Every `q`-term convex decomposition `P = ∑ i, w i • X i` into normalized PSD
  Choi matrices satisfies the rank-sum lower bound `r + (q - 1) * k ≤ ∑ i, (X i).rank`.
- Whenever `k ≤ m` and `q * (m - k) < r - k`, no `q`-term convex decomposition
  (even with unequal positive weights) into rank-`≤ m` channels exists, and in
  particular `¬ Mixture P q` (for `0 < q`).
- Taking `k = 1`, `r = t * m`, `m ≥ 2 * t` (`t ≥ 2`) disproves the naive
  Choi-rank-only `⌈r / m⌉` bound: rank-`t * m` channels need strictly more than
  `t` rank-`≤ m` summands.
- Every equal-marginal split `X ∈ splits P` satisfies `r + k ≤ X.rank + (P - X).rank`,
  complementing the upper bound `X.rank + (P - X).rank ≤ P.rank + m` from
  `balanced_split`.
-/

noncomputable section

namespace TruthMines.RuskaiAudenaert

open Matrix Set Module
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder

private lemma posDef_isUnit_det' {r : ℕ} {A : Mat (Fin r)} (hA : A.PosDef) : IsUnit A.det := by
  by_contra h
  have hdet0 : A.det = 0 := by
    by_contra hne
    exact h (isUnit_iff_ne_zero.mpr hne)
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hpos := hA.dotProduct_mulVec_pos hv_ne
  rw [hv0, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

private lemma rank_mul_mul_le {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (A : Matrix α β ℂ) (B : Matrix β γ ℂ) (C : Matrix γ α ℂ) :
    (A * B * C).rank ≤ B.rank := by
  unfold Matrix.rank
  have hmul : (A * B * C).mulVecLin = A.mulVecLin.comp (B.mulVecLin.comp C.mulVecLin) := by
    rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, LinearMap.comp_assoc]
  rw [hmul, LinearMap.range_comp]
  have hle : LinearMap.range (B.mulVecLin.comp C.mulVecLin) ≤ LinearMap.range B.mulVecLin :=
    LinearMap.range_comp_le_range C.mulVecLin B.mulVecLin
  exact (Submodule.finrank_map_le A.mulVecLin _).trans (Submodule.finrank_mono hle)

private lemma rank_add_le {ι : Type*} [Fintype ι] (A B : Mat ι) :
    (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  have hle : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.add_mulVec]
    exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  have hmono := Submodule.finrank_mono hle
  omega

private lemma rank_sum_le {ι κ : Type*} [Fintype ι] (s : Finset κ) (f : κ → Mat ι) :
    (∑ i ∈ s, f i).rank ≤ ∑ i ∈ s, (f i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, Matrix.rank_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (rank_add_le (f a) (∑ i ∈ s, f i)).trans (Nat.add_le_add_left ih _)

private lemma rank_smul_le {ι : Type*} [Fintype ι] (c : ℝ) (A : Mat ι) :
    (c • A).rank ≤ A.rank := by
  by_cases hc : c = 0
  · subst hc
    rw [zero_smul, Matrix.rank_zero]
    exact Nat.zero_le _
  · exact rank_of_null_le (null_scale hc).ge

private lemma rank_smul_eq {ι : Type*} [Fintype ι] {c : ℝ} (hc : c ≠ 0) (A : Mat ι) :
    (c • A).rank = A.rank :=
  le_antisymm (rank_of_null_le (null_scale hc).ge) (rank_of_null_le (null_scale hc).le)

private lemma posSemidef_sum {ι κ : Type*} [Fintype ι] (s : Finset κ) (f : κ → Mat ι)
    (hf : ∀ i ∈ s, (f i).PosSemidef) : (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [Matrix.PosSemidef.zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Factorization of any PSD matrix dominated by `Vᴴ * V` through `V`. -/
private theorem factor_through_V {r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix (Fin r) ι ℂ) (hVVH : (V * Vᴴ).PosDef)
    {X : Mat ι} (hX : X.PosSemidef)
    (hdom : ∃ c : ℝ, 0 < c ∧ (Vᴴ * V - c • X).PosSemidef) :
    ∃ Q : Mat (Fin r), Q.PosSemidef ∧ X = Vᴴ * Q * V ∧ X.rank = Q.rank := by
  obtain ⟨c, hc_pos, hdiff⟩ := hdom
  have hunit : IsUnit (V * Vᴴ).det := posDef_isUnit_det' hVVH
  let inv : Mat (Fin r) := (V * Vᴴ)⁻¹
  have hinv_left : inv * (V * Vᴴ) = 1 := Matrix.nonsing_inv_mul (V * Vᴴ) hunit
  have hinv_right : (V * Vᴴ) * inv = 1 := Matrix.mul_nonsing_inv (V * Vᴴ) hunit
  have hinvH : inv.IsHermitian := by
    have h1 : (V * Vᴴ)ᴴ * invᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hinv_left, Matrix.conjTranspose_one]
    rw [hVVH.isHermitian.eq] at h1
    have h2 : inv * ((V * Vᴴ) * invᴴ) = inv * 1 := congrArg (inv * ·) h1
    rw [← Matrix.mul_assoc, hinv_left, one_mul, mul_one] at h2
    exact h2
  let Q : Mat (Fin r) := inv * V * X * Vᴴ * inv
  have hQ_psd : Q.PosSemidef := by
    have hQeq : Q = (inv * V) * X * (inv * V)ᴴ := by
      simp only [Q, Matrix.conjTranspose_mul, hinvH.eq, Matrix.mul_assoc]
    rw [hQeq]
    exact hX.mul_mul_conjTranspose_same (inv * V)
  let proj : Mat ι := Vᴴ * inv * V
  have hprojH : proj.IsHermitian := by
    simp only [proj, IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hinvH.eq, Matrix.mul_assoc]
  have hVproj : V * proj = V := by
    calc V * proj = ((V * Vᴴ) * inv) * V := by simp only [proj, Matrix.mul_assoc]
      _ = V := by rw [hinv_right, Matrix.one_mul]
  have hXproj : X * proj = X := by
    have hvec : ∀ u : ι → ℂ, X *ᵥ ((1 - proj) *ᵥ u) = 0 := by
      intro u
      let z : ι → ℂ := (1 - proj) *ᵥ u
      have hVz : V *ᵥ z = 0 := by
        simp only [z, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub,
          Matrix.mulVec_mulVec, hVproj, sub_self]
      have hVVz : (Vᴴ * V) *ᵥ z = 0 := by
        rw [← Matrix.mulVec_mulVec, hVz, Matrix.mulVec_zero]
      have h0 : 0 ≤ star z ⬝ᵥ (Vᴴ * V - c • X) *ᵥ z := hdiff.dotProduct_mulVec_nonneg z
      have h1 : star z ⬝ᵥ (Vᴴ * V - c • X) *ᵥ z = -(c : ℂ) * (star z ⬝ᵥ X *ᵥ z) := by
        rw [Matrix.sub_mulVec, hVVz, zero_sub, Matrix.smul_mulVec,
          dotProduct_neg, dotProduct_smul, Complex.real_smul]
        ring
      have hge : 0 ≤ star z ⬝ᵥ X *ᵥ z := hX.dotProduct_mulVec_nonneg z
      have hre_ge : 0 ≤ (star z ⬝ᵥ X *ᵥ z).re := (Complex.nonneg_iff.mp hge).1
      have him_eq : (star z ⬝ᵥ X *ᵥ z).im = 0 := ((Complex.nonneg_iff.mp hge).2).symm
      rw [h1] at h0
      have hre_le : 0 ≤ (-(c : ℂ) * (star z ⬝ᵥ X *ᵥ z)).re := (Complex.nonneg_iff.mp h0).1
      have hre_calc : (-(c : ℂ) * (star z ⬝ᵥ X *ᵥ z)).re = -c * (star z ⬝ᵥ X *ᵥ z).re := by
        simp [him_eq]
      rw [hre_calc] at hre_le
      have hre0 : (star z ⬝ᵥ X *ᵥ z).re = 0 := by nlinarith
      have hdot0 : star z ⬝ᵥ X *ᵥ z = 0 := Complex.ext hre0 him_eq
      exact hX.dotProduct_mulVec_zero_iff.mp hdot0
    ext i j
    have h := congrFun (hvec (Pi.single j 1)) i
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.mul_sub, Matrix.mul_one] at h
    exact (sub_eq_zero.mp h).symm
  have hprojX : proj * X = X := by
    have h := congrArg Matrix.conjTranspose hXproj
    rw [Matrix.conjTranspose_mul, hprojH.eq, hX.isHermitian.eq] at h
    exact h
  have hfactor : X = Vᴴ * Q * V := by
    calc X = proj * X := hprojX.symm
      _ = proj * (X * proj) := by rw [hXproj]
      _ = Vᴴ * Q * V := by simp only [proj, Q, Matrix.mul_assoc]
  have hrank : X.rank = Q.rank := by
    have hle1 : X.rank ≤ Q.rank := by
      rw [hfactor]
      exact rank_mul_mul_le Vᴴ Q V
    have hle2 : Q.rank ≤ X.rank := by
      have hQeq : Q = (inv * V) * X * (Vᴴ * inv) := by simp only [Q, Matrix.mul_assoc]
      rw [hQeq]
      exact rank_mul_mul_le (inv * V) X (Vᴴ * inv)
    exact le_antisymm hle1 hle2
  exact ⟨Q, hQ_psd, hfactor, hrank⟩

/-- If `Q : Mat (Fin r)` agrees with the identity on the first `k` rows and columns,
then `Q.rank = k + R.rank` where `R` is the bottom-right `(r - k) × (r - k)` block. -/
private theorem rank_eq_add_block_rank {r k : ℕ} (hk : k ≤ r) (Q : Mat (Fin r))
    (hQ : ∀ u v : Fin r, u.1 < k ∨ v.1 < k → Q u v = (1 : Mat (Fin r)) u v) :
    Q.rank = k + (Matrix.of fun a b : Fin (r - k) =>
      Q ⟨k + a.1, by omega⟩ ⟨k + b.1, by omega⟩).rank := by
  let R : Mat (Fin (r - k)) := Matrix.of fun a b =>
    Q ⟨k + a.1, by omega⟩ ⟨k + b.1, by omega⟩
  let e : (Fin r → ℂ) ≃ₗ[ℂ] (Fin k → ℂ) × (Fin (r - k) → ℂ) :=
    { toFun := fun v => (fun a => v ⟨a.1, by omega⟩, fun b => v ⟨k + b.1, by omega⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun p u => if h : u.1 < k then p.1 ⟨u.1, h⟩ else p.2 ⟨u.1 - k, by omega⟩
      left_inv := fun v => by
        ext u
        by_cases h : u.1 < k
        · simp [h]
        · simp only [h, ↓reduceDIte]
          congr 1
          exact Fin.ext (by dsimp; omega)
      right_inv := fun p => by
        apply Prod.ext
        · ext a; simp [a.2]
        · ext a
          have h : ¬ (k + a.1 < k) := by omega
          simp only [h, ↓reduceDIte]
          exact congrArg p.2 (Fin.ext (Nat.add_sub_cancel_left k a.1)) }
  have hconj : e.toLinearMap.comp (Q.mulVecLin.comp e.symm.toLinearMap) =
      LinearMap.prodMap LinearMap.id R.mulVecLin := by
    apply LinearMap.ext
    rintro ⟨x, y⟩
    apply Prod.ext
    · ext a
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Matrix.mulVecLin_apply,
        LinearMap.prodMap_apply, LinearMap.id_apply, e, LinearMap.coe_mk,
        AddHom.coe_mk, mulVec, dotProduct]
      rw [Finset.sum_eq_single (⟨a.1, by omega⟩ : Fin r)]
      · rw [hQ _ _ (Or.inl a.2), Matrix.one_apply_eq, one_mul]
        simp [a.2]
      · intro j _ hj
        rw [hQ _ _ (Or.inl a.2), Matrix.one_apply_ne (Ne.symm hj), zero_mul]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · ext a
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Matrix.mulVecLin_apply,
        LinearMap.prodMap_apply, LinearMap.id_apply, e, LinearMap.coe_mk,
        AddHom.coe_mk, mulVec, dotProduct, R, of_apply]
      have hsplit : (∑ j : Fin r, Q ⟨k + a.1, by omega⟩ j *
          (if h : j.1 < k then x ⟨j.1, h⟩ else y ⟨j.1 - k, by omega⟩)) =
          ∑ b : Fin (r - k), Q ⟨k + a.1, by omega⟩ ⟨k + b.1, by omega⟩ * y b := by
        let s : Finset (Fin r) := Finset.univ.filter fun j : Fin r => k ≤ j.1
        have hfilt : (∑ j : Fin r, Q ⟨k + a.1, by omega⟩ j *
            (if h : j.1 < k then x ⟨j.1, h⟩ else y ⟨j.1 - k, by omega⟩)) =
            ∑ j ∈ s, Q ⟨k + a.1, by omega⟩ j *
              (if h : j.1 < k then x ⟨j.1, h⟩ else y ⟨j.1 - k, by omega⟩) := by
          rw [← Finset.sum_subset (Finset.filter_subset (fun j : Fin r => k ≤ j.1) Finset.univ)]
          intro j _ hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj
          have hne : (⟨k + a.1, by omega⟩ : Fin r) ≠ j := by
            intro heq
            have := congrArg Fin.val heq
            dsimp at this
            omega
          rw [hQ _ _ (Or.inr hj), Matrix.one_apply_ne hne, zero_mul]
        rw [hfilt]
        refine Finset.sum_bij (fun j hj => ⟨j.1 - k, by
            simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro j₁ hj₁ j₂ hj₂ heq
          simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
          have hval := congrArg Fin.val heq
          dsimp at hval
          exact Fin.ext (by omega)
        · intro b _
          refine ⟨⟨k + b.1, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
          simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · intro j hj
          simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hnot : ¬ (j.1 < k) := by omega
          simp only [hnot, ↓reduceDIte]
          congr 2
          exact Fin.ext (by dsimp; omega)
      exact hsplit
  have hrange_eq :
      LinearMap.range (e.toLinearMap.comp (Q.mulVecLin.comp e.symm.toLinearMap)) =
      (⊤ : Submodule ℂ (Fin k → ℂ)).prod (LinearMap.range R.mulVecLin) := by
    rw [hconj, LinearMap.range_prodMap, LinearMap.range_id]
  have hfin_lhs :
      Module.finrank ℂ (LinearMap.range (e.toLinearMap.comp (Q.mulVecLin.comp e.symm.toLinearMap))) =
      Q.rank := by
    unfold Matrix.rank
    rw [LinearMap.range_comp, LinearMap.range_comp]
    have hsurj : LinearMap.range e.symm.toLinearMap = ⊤ :=
      LinearMap.range_eq_top.mpr e.symm.surjective
    rw [hsurj, Submodule.map_top]
    exact LinearEquiv.finrank_map_eq e (LinearMap.range Q.mulVecLin)
  have hfin_rhs :
      Module.finrank ℂ ((⊤ : Submodule ℂ (Fin k → ℂ)).prod (LinearMap.range R.mulVecLin)) =
      k + R.rank := by
    unfold Matrix.rank
    let eprod : ((⊤ : Submodule ℂ (Fin k → ℂ)).prod (LinearMap.range R.mulVecLin)) ≃ₗ[ℂ]
        (Fin k → ℂ) × (LinearMap.range R.mulVecLin) :=
      { toFun := fun p => (p.1.1, ⟨p.1.2, p.2.2⟩)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun q => ⟨(q.1, q.2.1), trivial, q.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [LinearEquiv.finrank_eq eprod, Module.finrank_prod, Module.finrank_pi, Fintype.card_fin]
  rw [← hfin_lhs, hrange_eq, hfin_rhs]

/-- **Convex rank-sum lower bound**: for any `1 ≤ m`, `1 ≤ r`, `k ≤ r`, and
`2 * k * r - k * k + 1 ≤ m * m`, there exists a normalized PSD Choi matrix
`P : Choi m (m * r)` of rank `r` such that every `q`-term convex decomposition
`P = ∑ i, w i • X i` into normalized PSD Choi matrices satisfies
`r + (q - 1) * k ≤ ∑ i, (X i).rank`. -/
theorem convex_rank_sum_lower_bound {m r k : ℕ}
    (hm : 1 ≤ m) (hr : 1 ≤ r) (hk : k ≤ r) (hdim : 2 * k * r - k * k + 1 ≤ m * m) :
    ∃ P : Choi m (m * r),
      P.PosSemidef ∧ marginal P = 1 ∧ P.rank = r ∧
      ∀ (q : ℕ) (w : Fin q → ℝ) (X : Fin q → Choi m (m * r)),
        (∀ i, 0 < w i) → (∑ i, w i = 1) →
        (∀ i, (X i).PosSemidef ∧ marginal (X i) = 1) →
        (∑ i, w i • X i = P) →
        r + (q - 1) * k ≤ ∑ i, (X i).rank := by
  obtain ⟨V, hVVH, hmarg_P, hrank_P, hrigid⟩ := exists_star_rigid_choi hm hr hk hdim
  let P : Choi m (m * r) := Vᴴ * V
  have hP_psd : P.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self V
  refine ⟨P, hP_psd, hmarg_P, hrank_P, ?_⟩
  intro q w X hw_pos hw_sum hX hdecomp
  have hq_pos : 1 ≤ q := by
    by_contra hq0
    have hqeq : q = 0 := by omega
    subst hqeq
    simp at hw_sum
  -- Factor each X i through V
  have hfac : ∀ i : Fin q, ∃ Q : Mat (Fin r),
      Q.PosSemidef ∧ X i = Vᴴ * Q * V ∧ (X i).rank = Q.rank := by
    intro i
    refine factor_through_V V hVVH (hX i).1 ⟨w i, hw_pos i, ?_⟩
    have hrem : P - w i • X i = ∑ j ∈ Finset.univ.erase i, w j • X j := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun j => w j • X j) (Finset.mem_univ i)
      rw [← hdecomp, ← hsplit]
      abel
    rw [hrem]
    exact posSemidef_sum _ _ fun j _ => (hX j).1.smul (hw_pos j).le
  choose Q hQ_psd hQ_eq hQ_rank using hfac
  -- Each Q i agrees with 1 on the k-star
  have hQ_star : ∀ i : Fin q, ∀ u v : Fin r, u.1 < k ∨ v.1 < k →
      Q i u v = (1 : Mat (Fin r)) u v := by
    intro i
    refine hrigid (Q i) (hQ_psd i).isHermitian ?_
    rw [← hQ_eq i]
    exact (hX i).2
  -- ∑ i, w i • Q i = 1
  have hQ_sum : ∑ i : Fin q, w i • Q i = 1 := by
    have hunit : IsUnit (V * Vᴴ).det := posDef_isUnit_det' hVVH
    let inv : Mat (Fin r) := (V * Vᴴ)⁻¹
    have hinv_left : inv * (V * Vᴴ) = 1 := Matrix.nonsing_inv_mul (V * Vᴴ) hunit
    have hinv_right : (V * Vᴴ) * inv = 1 := Matrix.mul_nonsing_inv (V * Vᴴ) hunit
    have hmid : Vᴴ * (∑ i : Fin q, w i • Q i) * V = Vᴴ * V := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      calc ∑ i : Fin q, Vᴴ * (w i • Q i) * V
          = ∑ i : Fin q, w i • (Vᴴ * Q i * V) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [Matrix.mul_smul, Matrix.smul_mul]
        _ = ∑ i : Fin q, w i • X i := Finset.sum_congr rfl fun i _ => by rw [← hQ_eq i]
        _ = P := hdecomp
    have hconj := congrArg (fun M => inv * V * M * Vᴴ * inv) hmid
    have hLHS : inv * V * (Vᴴ * (∑ i : Fin q, w i • Q i) * V) * Vᴴ * inv =
        ∑ i : Fin q, w i • Q i := by
      calc inv * V * (Vᴴ * (∑ i : Fin q, w i • Q i) * V) * Vᴴ * inv
          = (inv * (V * Vᴴ)) * (∑ i : Fin q, w i • Q i) * ((V * Vᴴ) * inv) := by
            simp [Matrix.mul_assoc]
        _ = ∑ i : Fin q, w i • Q i := by rw [hinv_left, hinv_right, one_mul, mul_one]
    have hRHS : inv * V * (Vᴴ * V) * Vᴴ * inv = 1 := by
      calc inv * V * (Vᴴ * V) * Vᴴ * inv
          = (inv * (V * Vᴴ)) * ((V * Vᴴ) * inv) := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [hinv_left, hinv_right, one_mul]
    rw [hLHS, hRHS] at hconj
    exact hconj
  -- Extract bottom-right (r - k) × (r - k) blocks
  let R : Fin q → Mat (Fin (r - k)) := fun i =>
    Matrix.of fun a b => Q i ⟨k + a.1, by omega⟩ ⟨k + b.1, by omega⟩
  have hR_sum : ∑ i : Fin q, w i • R i = 1 := by
    ext a b
    have h := congrFun (congrFun hQ_sum ⟨k + a.1, by omega⟩) ⟨k + b.1, by omega⟩
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply, R, Matrix.of_apply] at h ⊢
    convert h using 1
    by_cases hab : a = b
    · subst hab; simp
    · have hne : (⟨k + a.1, by omega⟩ : Fin r) ≠ ⟨k + b.1, by omega⟩ := by
        intro heq
        apply hab
        have hval := congrArg Fin.val heq
        dsimp at hval
        exact Fin.ext (by omega)
      simp [hab, hne]
  have hR_rank_sum : r - k ≤ ∑ i : Fin q, (R i).rank := by
    have h1 : (1 : Mat (Fin (r - k))).rank = r - k := by
      rw [Matrix.rank_one, Fintype.card_fin]
    calc r - k = (1 : Mat (Fin (r - k))).rank := h1.symm
      _ = (∑ i : Fin q, w i • R i).rank := by rw [hR_sum]
      _ ≤ ∑ i : Fin q, (w i • R i).rank := rank_sum_le Finset.univ _
      _ ≤ ∑ i : Fin q, (R i).rank :=
          Finset.sum_le_sum fun i _ => rank_smul_le (w i) (R i)
  have hX_rank_eq : ∀ i : Fin q, (X i).rank = k + (R i).rank := fun i => by
    rw [hQ_rank i]
    exact rank_eq_add_block_rank hk (Q i) (hQ_star i)
  have hsum_eq : ∑ i : Fin q, (X i).rank = q * k + ∑ i : Fin q, (R i).rank := by
    simp_rw [hX_rank_eq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  have hmul_eq : r + (q - 1) * k = q * k + (r - k) := by
    have hq1 : q = (q - 1) + 1 := (Nat.sub_add_cancel hq_pos).symm
    conv_rhs => rw [hq1, Nat.add_mul, one_mul]
    omega
  omega

/-- **Failure of `q`-term rank-`≤ m` convex decompositions**: whenever `k ≤ m` and
`2 * k * r - k * k + 1 ≤ m * m`, there exists a normalized PSD Choi matrix
`P : Choi m (m * r)` of rank `r` that admits no `q`-term convex decomposition
(with any positive weights) into normalized PSD Choi matrices of rank `≤ m`
whenever `q * (m - k) < r - k`, and in particular satisfies `¬ Mixture P q`
for every positive `q` with `q * (m - k) < r - k`. -/
theorem no_convex_rank_m_decomposition {m r k : ℕ}
    (hm : 1 ≤ m) (hr : 1 ≤ r) (hk : k ≤ r) (hkm : k ≤ m)
    (hdim : 2 * k * r - k * k + 1 ≤ m * m) :
    ∃ P : Choi m (m * r),
      P.PosSemidef ∧ marginal P = 1 ∧ P.rank = r ∧
      (∀ (q : ℕ), q * (m - k) < r - k →
        ¬ ∃ (w : Fin q → ℝ) (X : Fin q → Choi m (m * r)),
          (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
          (∀ i, (X i).PosSemidef ∧ marginal (X i) = 1 ∧ (X i).rank ≤ m) ∧
          ∑ i, w i • X i = P) ∧
      (∀ q : ℕ, 0 < q → q * (m - k) < r - k → ¬ Mixture P q) := by
  obtain ⟨P, hP_psd, hP_marg, hP_rank, hbound⟩ := convex_rank_sum_lower_bound hm hr hk hdim
  refine ⟨P, hP_psd, hP_marg, hP_rank, ?_, ?_⟩
  · intro q hq ⟨w, X, hw_pos, hw_sum, hX, hdecomp⟩
    have hq_pos : 1 ≤ q := by
      by_contra hq0
      have hqeq : q = 0 := by omega
      subst hqeq
      simp at hw_sum
    have hlb := hbound q w X hw_pos hw_sum (fun i => ⟨(hX i).1, (hX i).2.1⟩) hdecomp
    have hub : ∑ i : Fin q, (X i).rank ≤ q * m := by
      calc ∑ i : Fin q, (X i).rank
          ≤ ∑ _i : Fin q, m := Finset.sum_le_sum fun i _ => (hX i).2.2
        _ = q * m := by simp [smul_eq_mul]
    have hstep1 : r + (q - 1) * k ≤ q * m := hlb.trans hub
    have hq1 : q = (q - 1) + 1 := (Nat.sub_add_cancel hq_pos).symm
    have hstep2 : r - k ≤ q * (m - k) := by
      have hmul : q * (m - k) + q * k = q * m := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hkm]
      have hqk : q * k = (q - 1) * k + k := by
        conv_lhs => rw [hq1, Nat.add_mul, one_mul]
      omega
    omega
  · intro q hq_pos hq ⟨X, hX, hsum⟩
    have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
    let w : Fin q → ℝ := fun _ => (q : ℝ)⁻¹
    have hw_pos : ∀ i : Fin q, 0 < w i := fun _ => inv_pos.mpr hqR
    have hw_sum : ∑ i : Fin q, w i = 1 := by
      simp [w, mul_inv_cancel₀ hqR.ne']
    have hdecomp : ∑ i : Fin q, w i • X i = P := by
      simp only [w, ← Finset.smul_sum, hsum, smul_smul, inv_mul_cancel₀ hqR.ne', one_smul]
    have hlb := hbound q w X hw_pos hw_sum (fun i => ⟨(hX i).1, (hX i).2.1⟩) hdecomp
    have hub : ∑ i : Fin q, (X i).rank ≤ q * m := by
      calc ∑ i : Fin q, (X i).rank
          ≤ ∑ _i : Fin q, m := Finset.sum_le_sum fun i _ => (hX i).2.2
        _ = q * m := by simp [smul_eq_mul]
    have hq1 : q = (q - 1) + 1 := (Nat.sub_add_cancel hq_pos).symm
    have hmul : q * (m - k) + q * k = q * m := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hkm]
    have hqk : q * k = (q - 1) * k + k := by
      conv_lhs => rw [hq1, Nat.add_mul, one_mul]
    omega

/-- **Disproof of the naive Choi-rank-only `⌈r / m⌉` bound**: for every `t ≥ 2`
and `m ≥ 2 * t`, there exists a normalized PSD Choi matrix `P : Choi m (m * (t * m))`
of rank `t * m` that admits no `t`-term convex decomposition (even with unequal
positive weights) into normalized PSD Choi matrices of rank `≤ m`, and in particular
satisfies `¬ Mixture P t`. -/
theorem no_t_term_decomposition_of_multiple_rank {t m : ℕ}
    (ht : 2 ≤ t) (hm : 2 * t ≤ m) :
    ∃ P : Choi m (m * (t * m)),
      P.PosSemidef ∧ marginal P = 1 ∧ P.rank = t * m ∧
      (¬ ∃ (w : Fin t → ℝ) (X : Fin t → Choi m (m * (t * m))),
        (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
        (∀ i, (X i).PosSemidef ∧ marginal (X i) = 1 ∧ (X i).rank ≤ m) ∧
        ∑ i, w i • X i = P) ∧
      ¬ Mixture P t := by
  have hm1 : 1 ≤ m := by omega
  have hr1 : 1 ≤ t * m := Nat.mul_pos (by omega) (by omega)
  have hdim : 2 * 1 * (t * m) - 1 * 1 + 1 ≤ m * m := by
    have hle : 2 * t * m ≤ m * m := Nat.mul_le_mul_right m hm
    have hpos : 1 ≤ 2 * (t * m) := by omega
    have heq : 2 * 1 * (t * m) - 1 * 1 + 1 = 2 * t * m := by
      have : 2 * 1 * (t * m) = 2 * t * m := by ring
      omega
    omega
  obtain ⟨P, hP_psd, hP_marg, hP_rank, hno_conv, hno_mix⟩ :=
    no_convex_rank_m_decomposition hm1 hr1 hr1 hm1 hdim
  have hlt : t * (m - 1) < t * m - 1 := by
    have hmul : t * (m - 1) + t = t * m := by
      calc t * (m - 1) + t = t * (m - 1) + t * 1 := by rw [mul_one]
        _ = t * (m - 1 + 1) := (Nat.mul_add t (m - 1) 1).symm
        _ = t * m := by rw [Nat.sub_add_cancel hm1]
    omega
  exact ⟨P, hP_psd, hP_marg, hP_rank, hno_conv t hlt, hno_mix t (by omega) hlt⟩

/-- **Half-split rank-overlap lower bound**: complementing `balanced_split`'s
upper bound `X.rank + (P - X).rank ≤ P.rank + m`, whenever `2 * k * r - k * k + 1 ≤ m * m`
there exists a normalized PSD Choi matrix `P : Choi m (m * r)` of rank `r` such that
every `X ∈ splits P` satisfies `r + k ≤ X.rank + (P - X).rank`. -/
theorem half_split_overlap_lower_bound {m r k : ℕ}
    (hm : 1 ≤ m) (hr : 1 ≤ r) (hk : k ≤ r) (hdim : 2 * k * r - k * k + 1 ≤ m * m) :
    ∃ P : Choi m (m * r),
      P.PosSemidef ∧ marginal P = 1 ∧ P.rank = r ∧
      ∀ X ∈ splits P, r + k ≤ X.rank + (P - X).rank := by
  obtain ⟨P, hP_psd, hP_marg, hP_rank, hbound⟩ := convex_rank_sum_lower_bound hm hr hk hdim
  refine ⟨P, hP_psd, hP_marg, hP_rank, ?_⟩
  intro X hX
  let w : Fin 2 → ℝ := fun _ => (1 / 2 : ℝ)
  let Y : Fin 2 → Choi m (m * r) := ![((2 : ℝ) • X), ((2 : ℝ) • (P - X))]
  have hw_pos : ∀ i : Fin 2, 0 < w i := fun _ => by norm_num [w]
  have hw_sum : ∑ i : Fin 2, w i = 1 := by norm_num [w, Fin.sum_univ_two]
  have hY : ∀ i : Fin 2, (Y i).PosSemidef ∧ marginal (Y i) = 1 := by
    intro i
    fin_cases i
    · change ((2 : ℝ) • X).PosSemidef ∧ marginal ((2 : ℝ) • X) = 1
      refine ⟨hX.1.smul (by norm_num : (0 : ℝ) ≤ 2), ?_⟩
      rw [map_smul, hX.2.2, hP_marg, smul_smul]
      norm_num
    · have hX' := split_symm hX
      change ((2 : ℝ) • (P - X)).PosSemidef ∧ marginal ((2 : ℝ) • (P - X)) = 1
      refine ⟨hX'.1.smul (by norm_num : (0 : ℝ) ≤ 2), ?_⟩
      rw [map_smul, hX'.2.2, hP_marg, smul_smul]
      norm_num
  have hdecomp : ∑ i : Fin 2, w i • Y i = P := by
    rw [Fin.sum_univ_two]
    simp only [w, Y, Matrix.cons_val_zero, Matrix.cons_val_one, smul_smul]
    norm_num
  have hlb := hbound 2 w Y hw_pos hw_sum hY hdecomp
  rw [Fin.sum_univ_two] at hlb
  simp only [Y, Matrix.cons_val_zero, Matrix.cons_val_one,
    rank_smul_eq (by norm_num : (2 : ℝ) ≠ 0)] at hlb
  omega

end TruthMines.RuskaiAudenaert
