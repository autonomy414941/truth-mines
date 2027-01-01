module

public import TruthMines.Core.Geometry.UnitCircleDistance

public import TruthMines.Results.LonelyRunnerCodimensionThree.FiveTorusStabilization

open TruthMines.Core.Geometry.UnitCircleDistance

set_option autoImplicit false

/-!
# Classification of `2`-Dimensional Subtori of `𝕋^5` Below `1 / 4` and Full `n ≥ 4` Stabilization

This module completes the character-matrix classification on `𝕋^5` and combines it with the
codimension-three dimension-collapse theorem (`CodimensionThreeCollapse.lean`) and the rational
five-form dichotomy (`FiveTorusStabilization.lean`):

1. **`fiveForm_loneliness_ge_quarter_or_b2Ext`**:
   Any rational five-form subtorus `fiveFormSubtorus α β cu cw` (`α ≠ 0`, `β ≠ 0`,
   `(cu, cw) ≠ (0, 0)`) either contains a witness `x` with `∀ i, 1 / 4 ≤ distInt (x i)` or is a
   signed coordinate permutation of `b2ExtSubtorus a b` for some `(a, b) ∈ ℤ^2 \ {(0, 0)}`.
2. **`five_no_free_coord_below_quarter_eq_b2Ext`** (settling the subtorus formulation of Vico Bonfioli's Conjecture 6 (`doi:10.5281/zenodo.24357912`, Section 7) at
   `n = 5` with `4`-divisibility and exact closed-form value, and closing the `[3 / 13, 1 / 4)`
   band at `n = 5` beyond Yi, Gill, Kim & Bu Theorem 1.7 / Supplement B Theorem B1.1(2)):
   Every proper no-free-coordinate `2`-dimensional subtorus `U ⊆ (ℝ/ℤ)^5` with
   `subtorusMaxLoneliness U < 1 / 4` (equivalently `subtorusCenterDist U > 1 / 4`) is a signed
   coordinate permutation of `b2ExtSubtorus a b` for some `(a, b) ∈ ℤ^2 \ {(0, 0)}`, and hence
   has `subtorusMaxLoneliness U = s(a, b) / (4 s(a, b) + 1)` (`s(a, b) = b2ExtIndex a b ≥ 2`) and
   `subtorusCenterDist U ∈ S_1(𝕋^4)`.
3. **`five_subtorus_spectrum_above_quarter_eq_four`** &
   **`codim_three_spectrum_stabilizes_above_quarter_from_four`**:
   `S_2(𝕋^5) ∩ (1 / 4, 1 / 2] = S_1(𝕋^4) ∩ (1 / 4, 1 / 2]`, and consequently for all `n ≥ 4`,
   `S_{n - 3}(𝕋^n) ∩ (1 / 4, 1 / 2] = S_1(𝕋^4) ∩ (1 / 4, 1 / 2]`.
-/

@[expose] public section

namespace TruthMines.LonelyRunnerCodimensionThree

open Module

/-! ### Section 1: Finite `(ZMod 2)^3` / `(ZMod 4)^3` Kernel Certificate for `5` Distinct Columns -/

private def det3Triple5 (a b c : ZMod 2 × ZMod 2 × ZMod 2) : ZMod 2 :=
  a.1 * (b.2.1 * c.2.2 - b.2.2 * c.2.1) -
  a.2.1 * (b.1 * c.2.2 - b.2.2 * c.1) +
  a.2.2 * (b.1 * c.2.1 - b.2.1 * c.1)

private def vec3ToTriple5 (v : Fin 3 → ZMod 2) : ZMod 2 × ZMod 2 × ZMod 2 :=
  (v 0, v 1, v 2)

private def tripleToVec35 (p : ZMod 2 × ZMod 2 × ZMod 2) : Fin 3 → ZMod 2 :=
  ![p.1, p.2.1, p.2.2]

private def allTriples5 : List (ZMod 2 × ZMod 2 × ZMod 2) :=
  [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1),
   (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1)]

private def nzTriples5 : List (ZMod 2 × ZMod 2 × ZMod 2) :=
  [(0, 0, 1), (0, 1, 0), (0, 1, 1),
   (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1)]

private def omittedPairDetOk : Bool :=
  allTriples5.all fun w₁ ↦
    allTriples5.all fun w₂ ↦
      nzTriples5.any fun a ↦
        nzTriples5.any fun b ↦
          nzTriples5.any fun c ↦
            decide (a ≠ w₁ ∧ b ≠ w₁ ∧ c ≠ w₁ ∧ a ≠ w₂ ∧ b ≠ w₂ ∧ c ≠ w₂ ∧ det3Triple5 a b c = 1)

private lemma omittedPairDetOk_true : omittedPairDetOk = true := by decide

private lemma mem_allTriples5 (w : ZMod 2 × ZMod 2 × ZMod 2) : w ∈ allTriples5 := by
  rcases w with ⟨x, y, z⟩
  fin_cases x <;> fin_cases y <;> fin_cases z <;> decide

private lemma nz_of_mem_nzTriples5 {p : ZMod 2 × ZMod 2 × ZMod 2} (hp : p ∈ nzTriples5) :
    p ≠ (0, 0, 0) := by
  intro h0
  subst h0
  revert hp
  decide

/-- Omitting at most `2` vectors `w₁, w₂` from `(ZMod 2)^3 \ {0}` leaves at least `5 > 3` nonzero
vectors, which cannot lie in a `2`-dimensional plane and therefore contain a basis `(a, b, c)` with
`det = 1` over `ZMod 2`. -/
private lemma exists_det_one_of_omitted_pair
    (w₁ w₂ : ZMod 2 × ZMod 2 × ZMod 2) :
    ∃ a b c : ZMod 2 × ZMod 2 × ZMod 2,
      a ≠ (0, 0, 0) ∧ b ≠ (0, 0, 0) ∧ c ≠ (0, 0, 0) ∧
      a ≠ w₁ ∧ b ≠ w₁ ∧ c ≠ w₁ ∧
      a ≠ w₂ ∧ b ≠ w₂ ∧ c ≠ w₂ ∧
      det3Triple5 a b c = 1 := by
  have hall := omittedPairDetOk_true
  dsimp [omittedPairDetOk] at hall
  rw [List.all_eq_true] at hall
  have h1 := hall w₁ (mem_allTriples5 w₁)
  rw [List.all_eq_true] at h1
  have h2 := h1 w₂ (mem_allTriples5 w₂)
  rw [List.any_eq_true] at h2
  rcases h2 with ⟨a, ha, h2⟩
  rw [List.any_eq_true] at h2
  rcases h2 with ⟨b, hb, h2⟩
  rw [List.any_eq_true] at h2
  rcases h2 with ⟨c, hc, hok⟩
  rw [decide_eq_true_eq] at hok
  rcases hok with ⟨haw₁, hbw₁, hcw₁, haw₂, hbw₂, hcw₂, hdet⟩
  exact ⟨a, b, c, nz_of_mem_nzTriples5 ha, nz_of_mem_nzTriples5 hb, nz_of_mem_nzTriples5 hc,
    haw₁, hbw₁, hcw₁, haw₂, hbw₂, hcw₂, hdet⟩

private lemma card_f2_three5 : Fintype.card (Fin 3 → ZMod 2) = 8 := by
  decide

private lemma zmod4_sq_eq_one5 :
    ∀ d : ZMod 4, ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) d = 1 → d * d = 1 := by
  decide

private lemma exists_det_one_mod2_five (S : Finset (Fin 3 → ZMod 2))
    (h0 : (0 : Fin 3 → ZMod 2) ∉ S) (hcard : 5 ≤ S.card) :
    ∃ v₀ ∈ S, ∃ v₁ ∈ S, ∃ v₂ ∈ S,
      det3Triple5 (vec3ToTriple5 v₀) (vec3ToTriple5 v₁) (vec3ToTriple5 v₂) = 1 := by
  classical
  let T : Finset (Fin 3 → ZMod 2) := (Finset.univ \ S).erase 0
  have h0_sdiff : (0 : Fin 3 → ZMod 2) ∈ Finset.univ \ S :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ 0, h0⟩
  have hT_card : T.card ≤ 2 := by
    dsimp [T]
    rw [Finset.card_erase_of_mem h0_sdiff, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, card_f2_three5]
    omega
  have hex_pair : ∃ w₁ w₂ : Fin 3 → ZMod 2,
      ∀ v : Fin 3 → ZMod 2, v ≠ 0 → v ≠ w₁ → v ≠ w₂ → v ∈ S := by
    by_cases hne : T.Nonempty
    · rcases hne with ⟨w₁, hw₁⟩
      let T' : Finset (Fin 3 → ZMod 2) := T.erase w₁
      have hT'_card : T'.card ≤ 1 := by
        dsimp [T']; rw [Finset.card_erase_of_mem hw₁]; omega
      by_cases hne' : T'.Nonempty
      · rcases hne' with ⟨w₂, hw₂⟩
        refine ⟨w₁, w₂, fun v hv0 hvw₁ hvw₂ ↦ ?_⟩
        by_contra hvS
        have hvT : v ∈ T :=
          Finset.mem_erase.mpr ⟨hv0, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvS⟩⟩
        have hvT' : v ∈ T' := Finset.mem_erase.mpr ⟨hvw₁, hvT⟩
        exact hvw₂ (Finset.card_le_one.mp hT'_card v hvT' w₂ hw₂)
      · refine ⟨w₁, w₁, fun v hv0 hvw₁ _ ↦ ?_⟩
        by_contra hvS
        have hvT : v ∈ T :=
          Finset.mem_erase.mpr ⟨hv0, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvS⟩⟩
        exact hne' ⟨v, Finset.mem_erase.mpr ⟨hvw₁, hvT⟩⟩
    · refine ⟨0, 0, fun v hv0 _ _ ↦ ?_⟩
      by_contra hvS
      have hvT : v ∈ T :=
        Finset.mem_erase.mpr ⟨hv0, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvS⟩⟩
      exact hne ⟨v, hvT⟩
  rcases hex_pair with ⟨w₁, w₂, hw⟩
  rcases exists_det_one_of_omitted_pair (vec3ToTriple5 w₁) (vec3ToTriple5 w₂) with
    ⟨a, b, c, ha0, hb0, hc0, haw₁, hbw₁, hcw₁, haw₂, hbw₂, hcw₂, hdet⟩
  have hmem : ∀ p : ZMod 2 × ZMod 2 × ZMod 2,
      p ≠ (0, 0, 0) → p ≠ vec3ToTriple5 w₁ → p ≠ vec3ToTriple5 w₂ → tripleToVec35 p ∈ S := by
    intro p hp0 hp1 hp2
    apply hw (tripleToVec35 p)
    · intro h
      apply hp0
      rcases p with ⟨p0, p1, p2⟩
      have h0' : p0 = 0 := congrArg (fun f ↦ f 0) h
      have h1' : p1 = 0 := congrArg (fun f ↦ f 1) h
      have h2' : p2 = 0 := congrArg (fun f ↦ f 2) h
      subst h0' h1' h2'; rfl
    · intro h
      apply hp1
      rcases p with ⟨p0, p1, p2⟩
      have h0' : p0 = w₁ 0 := congrArg (fun f ↦ f 0) h
      have h1' : p1 = w₁ 1 := congrArg (fun f ↦ f 1) h
      have h2' : p2 = w₁ 2 := congrArg (fun f ↦ f 2) h
      dsimp [vec3ToTriple5]; rw [h0', h1', h2']
    · intro h
      apply hp2
      rcases p with ⟨p0, p1, p2⟩
      have h0' : p0 = w₂ 0 := congrArg (fun f ↦ f 0) h
      have h1' : p1 = w₂ 1 := congrArg (fun f ↦ f 1) h
      have h2' : p2 = w₂ 2 := congrArg (fun f ↦ f 2) h
      dsimp [vec3ToTriple5]; rw [h0', h1', h2']
  have hrt : ∀ p : ZMod 2 × ZMod 2 × ZMod 2, vec3ToTriple5 (tripleToVec35 p) = p := by
    rintro ⟨p0, p1, p2⟩; rfl
  refine ⟨tripleToVec35 a, hmem a ha0 haw₁ haw₂, tripleToVec35 b, hmem b hb0 hbw₁ hbw₂,
    tripleToVec35 c, hmem c hc0 hcw₁ hcw₂, ?_⟩
  rw [hrt a, hrt b, hrt c]
  exact hdet

private def v4Vec5 (k : Fin 4) : ZMod 2 × ZMod 2 × ZMod 2 :=
  match k with
  | 0 => (1, 1, 0)
  | 1 => (1, 0, 1)
  | 2 => (0, 1, 1)
  | 3 => (1, 1, 1)

private def tripleCoord5 (p : ZMod 2 × ZMod 2 × ZMod 2) (s : Fin 3) : ZMod 2 :=
  match s with
  | 0 => p.1
  | 1 => p.2.1
  | 2 => p.2.2

private lemma mem_v4Vec5_of_valid :
    ∀ c : ZMod 2 × ZMod 2 × ZMod 2,
      c ≠ (0, 0, 0) → c ≠ (1, 0, 0) → c ≠ (0, 1, 0) → c ≠ (0, 0, 1) →
      ∃ k : Fin 4, c = v4Vec5 k := by
  decide

/-- For any two distinct vectors `v4Vec5 k₀ ≠ v4Vec5 k₁` in `V₄`, either one of them is `(1, 1, 1)`
(`k = 3`), or there exists a unique zero row `s₀ : Fin 3` of their sum where `v4Vec5 k₀` has entry
`1` while the other two rows have odd sum `1`. -/
private lemma exists_pivot_two_v4 :
    ∀ k₀ k₁ : Fin 4, k₀ ≠ k₁ →
      (∀ s : Fin 3, tripleCoord5 (v4Vec5 k₀) s = 1) ∨
      (∀ s : Fin 3, tripleCoord5 (v4Vec5 k₁) s = 1) ∨
      (∃ s₀ : Fin 3,
        tripleCoord5 (v4Vec5 k₀) s₀ = 1 ∧
        (s₀ = 0 ∨ tripleCoord5 (v4Vec5 k₀) 0 + tripleCoord5 (v4Vec5 k₁) 0 = 1) ∧
        (s₀ = 1 ∨ tripleCoord5 (v4Vec5 k₀) 1 + tripleCoord5 (v4Vec5 k₁) 1 = 1) ∧
        (s₀ = 2 ∨ tripleCoord5 (v4Vec5 k₀) 2 + tripleCoord5 (v4Vec5 k₁) 2 = 1)) := by
  decide

/-- For any `3 × 5` integer matrix `C` whose `5` columns modulo `2` are pairwise distinct and
nonzero in `(ZMod 2)^3 \ {0}`, there exists `m : Fin 5 → ZMod 4` with `∀ j, m j ≠ 0` and
`∀ s, ∑ j, (C s j : ZMod 4) * m j = 0`. -/
private lemma exists_zmod4_kernel_of_five_distinct_mod2 (C : Fin 3 → Fin 5 → ℤ)
    (hnz : ∀ j : Fin 5, (fun s : Fin 3 ↦ (C s j : ZMod 2)) ≠ 0)
    (hinj : Function.Injective (fun j : Fin 5 ↦ fun s : Fin 3 ↦ (C s j : ZMod 2))) :
    ∃ m : Fin 5 → ZMod 4,
      (∀ j : Fin 5, m j ≠ 0) ∧
      (∀ s : Fin 3, (∑ j : Fin 5, (C s j : ZMod 4) * m j) = 0) := by
  let π : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
  have hπ_int : ∀ z : ℤ, π (z : ZMod 4) = (z : ZMod 2) := fun z ↦ map_intCast π z
  let col2 : Fin 5 → (Fin 3 → ZMod 2) := fun j s ↦ (C s j : ZMod 2)
  let S : Finset (Fin 3 → ZMod 2) := Finset.univ.image col2
  have h0_not_S : (0 : Fin 3 → ZMod 2) ∉ S := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
    exact hnz j hj
  have hS_card : 5 ≤ S.card := by
    rw [Finset.card_image_of_injective _ hinj]
    simp
  rcases exists_det_one_mod2_five S h0_not_S hS_card with
    ⟨v₀, hv₀, v₁, hv₁, v₂, hv₂, hdet2_raw⟩
  rcases Finset.mem_image.mp hv₀ with ⟨i₀, _, rfl⟩
  rcases Finset.mem_image.mp hv₁ with ⟨i₁, _, rfl⟩
  rcases Finset.mem_image.mp hv₂ with ⟨i₂, _, rfl⟩
  let idxB : Fin 3 → Fin 5 := ![i₀, i₁, i₂]
  let MB2 : Matrix (Fin 3) (Fin 3) (ZMod 2) := Matrix.of fun s r ↦ col2 (idxB r) s
  have hdet2 : MB2.det = 1 := by
    rw [Matrix.det_fin_three]
    dsimp [MB2, idxB, det3Triple5, vec3ToTriple5] at hdet2_raw ⊢
    linear_combination hdet2_raw
  have hidxB_inj : Function.Injective idxB := by
    intro r₁ r₂ heq
    by_contra hne
    have hcol_eq : ∀ s : Fin 3, MB2 s r₁ = MB2 s r₂ := fun s ↦ by
      dsimp [MB2]; rw [heq]
    have hdet0 : MB2.det = 0 := Matrix.det_zero_of_column_eq hne hcol_eq
    rw [hdet2] at hdet0
    exact one_ne_zero hdet0
  let compSet : Finset (Fin 5) := Finset.univ \ Finset.univ.image idxB
  have hcomp_card : compSet.card = 2 := by
    dsimp [compSet]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_image_of_injective _ hidxB_inj]
    simp
  obtain ⟨eComp⟩ : Nonempty (Fin 2 ≃ {j : Fin 5 // j ∈ compSet}) :=
    ⟨(Fintype.equivFinOfCardEq (by simpa using hcomp_card)).symm⟩
  let idxR : Fin 2 → Fin 5 := fun t ↦ (eComp t).1
  have hidxR_inj : Function.Injective idxR := fun t₁ t₂ h ↦
    eComp.injective (Subtype.ext h)
  have hdisj : ∀ (r : Fin 3) (t : Fin 2), idxB r ≠ idxR t := by
    intro r t heq
    have hmem : idxR t ∈ compSet := (eComp t).2
    rw [← heq] at hmem
    exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_image_of_mem idxB (Finset.mem_univ r))
  let B : Matrix (Fin 3) (Fin 3) (ZMod 4) := Matrix.of fun s r ↦ (C s (idxB r) : ZMod 4)
  have hπB_det : π B.det = 1 := by
    rw [RingHom.map_det]
    have hmat : π.mapMatrix B = MB2 := by
      ext s r
      change π (C s (idxB r) : ZMod 4) = col2 (idxB r) s
      exact hπ_int _
    rw [hmat, hdet2]
  have hdet_sq : B.det * B.det = 1 := zmod4_sq_eq_one5 B.det hπB_det
  let Binv : Matrix (Fin 3) (Fin 3) (ZMod 4) := B.det • B.adjugate
  have hBBinv : B * Binv = 1 := by
    dsimp [Binv]
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hdet_sq, one_smul]
  let CR : Matrix (Fin 3) (Fin 2) (ZMod 4) := Matrix.of fun s t ↦ (C s (idxR t) : ZMod 4)
  obtain ⟨R, hBR⟩ : ∃ R : Matrix (Fin 3) (Fin 2) (ZMod 4), B * R = CR :=
    ⟨Binv * CR, by rw [← Matrix.mul_assoc, hBBinv, Matrix.one_mul]⟩
  let M2 : Fin 3 → Fin 2 → ZMod 2 := fun s t ↦ π (R s t)
  have hBM2 : ∀ (s : Fin 3) (t : Fin 2),
      (∑ r : Fin 3, col2 (idxB r) s * M2 r t) = col2 (idxR t) s := by
    intro s t
    have hentry : (B * R) s t = CR s t := congrArg (fun M ↦ M s t) hBR
    have hmap := congrArg π hentry
    simp only [Matrix.mul_apply, map_sum, map_mul] at hmap
    have hCR : π (CR s t) = col2 (idxR t) s := hπ_int _
    rw [← hCR, ← hmap]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    change col2 (idxB r) s * π (R r t) = π (B s r) * π (R r t)
    congr 1
    exact (hπ_int _).symm
  have hM2_nz : ∀ t : Fin 2, ∃ s : Fin 3, M2 s t ≠ 0 := by
    intro t
    by_contra hall
    apply hnz (idxR t)
    ext s
    have h0r : ∀ r : Fin 3, M2 r t = 0 := fun r ↦ by
      by_contra hr; exact hall ⟨r, hr⟩
    change col2 (idxR t) s = 0
    rw [← hBM2 s t]
    simp [h0r]
  have hM2_dist : ∃ s : Fin 3, M2 s 0 ≠ M2 s 1 := by
    by_contra hall
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    apply h01
    apply hidxR_inj
    apply hinj
    ext s
    have h12 : ∀ r : Fin 3, M2 r 0 = M2 r 1 := fun r ↦ by
      by_contra hr; exact hall ⟨r, hr⟩
    change col2 (idxR 0) s = col2 (idxR 1) s
    rw [← hBM2 s 0, ← hBM2 s 1]
    simp [h12]
  have hM2_not_e : ∀ (t : Fin 2) (r : Fin 3), ∃ s : Fin 3, M2 s t ≠ (if s = r then 1 else 0) := by
    intro t r₀
    by_contra hall
    apply hdisj r₀ t
    apply hinj
    ext s
    have hr : ∀ r : Fin 3, M2 r t = (if r = r₀ then 1 else 0) := fun r ↦ by
      by_contra hne; exact hall ⟨r, hne⟩
    change col2 (idxB r₀) s = col2 (idxR t) s
    rw [← hBM2 s t]
    simp [hr]
  -- Extract a nonzero `y : Fin 2 → ZMod 4` with `∀ s, ∑ t, R s t * y t ≠ 0`:
  have hex_y : ∃ y : Fin 2 → ZMod 4,
      (∀ t : Fin 2, y t ≠ 0) ∧ (∀ s : Fin 3, (∑ t : Fin 2, R s t * y t) ≠ 0) := by
    let cM : Fin 2 → ZMod 2 × ZMod 2 × ZMod 2 := fun t ↦ (M2 0 t, M2 1 t, M2 2 t)
    have hcM_nz : ∀ t : Fin 2, cM t ≠ (0, 0, 0) := by
      intro t h0
      rcases hM2_nz t with ⟨s, hs⟩
      apply hs
      fin_cases s
      · exact congrArg Prod.fst h0
      · exact congrArg (fun p ↦ p.2.1) h0
      · exact congrArg (fun p ↦ p.2.2) h0
    have hcM_dist : cM 0 ≠ cM 1 := by
      intro heq
      rcases hM2_dist with ⟨s, hs⟩
      apply hs
      fin_cases s
      · exact congrArg Prod.fst heq
      · exact congrArg (fun p ↦ p.2.1) heq
      · exact congrArg (fun p ↦ p.2.2) heq
    have hcM_not_e : ∀ t : Fin 2,
        cM t ≠ (1, 0, 0) ∧ cM t ≠ (0, 1, 0) ∧ cM t ≠ (0, 0, 1) := by
      intro t
      refine ⟨?_, ?_, ?_⟩
      · intro h; rcases hM2_not_e t 0 with ⟨s, hs⟩; apply hs; fin_cases s
        · exact congrArg Prod.fst h
        · exact congrArg (fun p ↦ p.2.1) h
        · exact congrArg (fun p ↦ p.2.2) h
      · intro h; rcases hM2_not_e t 1 with ⟨s, hs⟩; apply hs; fin_cases s
        · exact congrArg Prod.fst h
        · exact congrArg (fun p ↦ p.2.1) h
        · exact congrArg (fun p ↦ p.2.2) h
      · intro h; rcases hM2_not_e t 2 with ⟨s, hs⟩; apply hs; fin_cases s
        · exact congrArg Prod.fst h
        · exact congrArg (fun p ↦ p.2.1) h
        · exact congrArg (fun p ↦ p.2.2) h
    rcases mem_v4Vec5_of_valid (cM 0) (hcM_nz 0)
      (hcM_not_e 0).1 (hcM_not_e 0).2.1 (hcM_not_e 0).2.2 with ⟨k₀, hk₀⟩
    rcases mem_v4Vec5_of_valid (cM 1) (hcM_nz 1)
      (hcM_not_e 1).1 (hcM_not_e 1).2.1 (hcM_not_e 1).2.2 with ⟨k₁, hk₁⟩
    have hk01 : k₀ ≠ k₁ := fun h ↦ hcM_dist (by rw [hk₀, hk₁, h])
    have hcoord_eq : ∀ (t : Fin 2) (s : Fin 3), tripleCoord5 (cM t) s = M2 s t := by
      intro t s; fin_cases s <;> rfl
    rcases exists_pivot_two_v4 k₀ k₁ hk01 with hall0 | hall1 | ⟨s₀, h1_raw, hs0_raw, hs1_raw, hs2_raw⟩
    · -- `cM 0 = (1, 1, 1)`: `y = ![1, 2]` gives `π ((R * y) s) = M2 s 0 = 1`:
      refine ⟨![1, 2], fun t ↦ by fin_cases t <;> decide, fun s ↦ ?_⟩
      intro h0
      have hmap := congrArg π h0
      rw [Fin.sum_univ_two] at hmap
      simp only [map_add, map_mul, map_zero] at hmap
      have hπ1 : π (1 : ZMod 4) = 1 := rfl
      have hπ2 : π (2 : ZMod 4) = 0 := rfl
      have hM2_s : M2 s 0 = 1 := by
        have h := hall0 s
        rw [← hk₀, hcoord_eq 0 s] at h
        exact h
      change M2 s 0 * π (![(1 : ZMod 4), 2] 0) + M2 s 1 * π (![(1 : ZMod 4), 2] 1) = 0 at hmap
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        hπ1, hπ2, mul_one, mul_zero, add_zero, hM2_s] at hmap
      exact one_ne_zero hmap
    · -- `cM 1 = (1, 1, 1)`: `y = ![2, 1]` gives `π ((R * y) s) = M2 s 1 = 1`:
      refine ⟨![2, 1], fun t ↦ by fin_cases t <;> decide, fun s ↦ ?_⟩
      intro h0
      have hmap := congrArg π h0
      rw [Fin.sum_univ_two] at hmap
      simp only [map_add, map_mul, map_zero] at hmap
      have hπ1 : π (1 : ZMod 4) = 1 := rfl
      have hπ2 : π (2 : ZMod 4) = 0 := rfl
      have hM2_s : M2 s 1 = 1 := by
        have h := hall1 s
        rw [← hk₁, hcoord_eq 1 s] at h
        exact h
      change M2 s 0 * π (![(2 : ZMod 4), 1] 0) + M2 s 1 * π (![(2 : ZMod 4), 1] 1) = 0 at hmap
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        hπ1, hπ2, mul_one, mul_zero, zero_add, hM2_s] at hmap
      exact one_ne_zero hmap
    · -- Pivot row `s₀` where `M2 s₀ 0 = 1` and `∀ s ≠ s₀, M2 s 0 + M2 s 1 = 1`:
      have hM2_one : M2 s₀ 0 = 1 := by
        rw [← hk₀, hcoord_eq 0 s₀] at h1_raw
        exact h1_raw
      have hM2_sum : ∀ s : Fin 3, s ≠ s₀ → M2 s 0 + M2 s 1 = 1 := by
        intro s hs
        rw [← hk₀, ← hk₁] at hs0_raw hs1_raw hs2_raw
        fin_cases s
        · simpa [hcoord_eq] using hs0_raw.resolve_left (Ne.symm hs)
        · simpa [hcoord_eq] using hs1_raw.resolve_left (Ne.symm hs)
        · simpa [hcoord_eq] using hs2_raw.resolve_left (Ne.symm hs)
      let ya : Fin 2 → ZMod 4 := ![1, 1]
      let yb : Fin 2 → ZMod 4 := ![3, 1]
      have hya_nz : ∀ t : Fin 2, ya t ≠ 0 := fun t ↦ by fin_cases t <;> decide
      have hyb_nz : ∀ t : Fin 2, yb t ≠ 0 := fun t ↦ by fin_cases t <;> decide
      have hRya_ne : ∀ s : Fin 3, s ≠ s₀ → (∑ t : Fin 2, R s t * ya t) ≠ 0 := by
        intro s hs h0
        have hmap := congrArg π h0
        rw [Fin.sum_univ_two] at hmap
        simp only [map_add, map_mul, map_zero] at hmap
        have hπ1 : π (1 : ZMod 4) = 1 := rfl
        change M2 s 0 * π (ya 0) + M2 s 1 * π (ya 1) = 0 at hmap
        dsimp [ya] at hmap
        rw [hπ1, mul_one, mul_one, hM2_sum s hs] at hmap
        exact one_ne_zero hmap
      have hRyb_ne : ∀ s : Fin 3, s ≠ s₀ → (∑ t : Fin 2, R s t * yb t) ≠ 0 := by
        intro s hs h0
        have hmap := congrArg π h0
        rw [Fin.sum_univ_two] at hmap
        simp only [map_add, map_mul, map_zero] at hmap
        have hπ1 : π (1 : ZMod 4) = 1 := rfl
        have hπ3 : π (3 : ZMod 4) = 1 := rfl
        change M2 s 0 * π (yb 0) + M2 s 1 * π (yb 1) = 0 at hmap
        dsimp [yb] at hmap
        rw [hπ3, hπ1, mul_one, mul_one, hM2_sum s hs] at hmap
        exact one_ne_zero hmap
      have hdiff_s₀ :
          (∑ t : Fin 2, R s₀ t * yb t) - (∑ t : Fin 2, R s₀ t * ya t) ≠ 0 := by
        rw [Fin.sum_univ_two, Fin.sum_univ_two]
        dsimp [ya, yb]
        have heq' : (R s₀ 0 * 3 + R s₀ 1 * 1) - (R s₀ 0 * 1 + R s₀ 1 * 1) = R s₀ 0 * (3 - 1) := by
          ring
        rw [heq']
        have h31 : ((3 : ZMod 4) - 1) = 2 := by decide
        rw [h31]
        have hmul2_ne : ∀ d : ZMod 4,
            ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) d = 1 → d * 2 ≠ 0 := by
          decide
        exact hmul2_ne (R s₀ 0) hM2_one
      by_cases ha0 : (∑ t : Fin 2, R s₀ t * ya t) ≠ 0
      · refine ⟨ya, hya_nz, fun s ↦ ?_⟩
        by_cases hs : s = s₀
        · subst hs; exact ha0
        · exact hRya_ne s hs
      · push Not at ha0
        have hb0 : (∑ t : Fin 2, R s₀ t * yb t) ≠ 0 := by
          intro h0; apply hdiff_s₀; rw [h0, ha0, sub_self]
        refine ⟨yb, hyb_nz, fun s ↦ ?_⟩
        by_cases hs : s = s₀
        · subst hs; exact hb0
        · exact hRyb_ne s hs
  rcases hex_y with ⟨y, hy_nz, hRy_nz⟩
  let x : Fin 3 → ZMod 4 := fun r ↦ -(∑ t : Fin 2, R r t * y t)
  have hx_nz : ∀ r : Fin 3, x r ≠ 0 := fun r ↦ neg_ne_zero.mpr (hRy_nz r)
  classical
  obtain ⟨m, hm_idxB, hm_idxR⟩ : ∃ m : Fin 5 → ZMod 4,
      (∀ r : Fin 3, m (idxB r) = x r) ∧ (∀ t : Fin 2, m (idxR t) = y t) := by
    let m0 : Fin 5 → ZMod 4 := fun j ↦
      if hj : j ∈ Finset.univ.image idxB then
        x (Finset.mem_image.mp hj).choose
      else
        y (eComp.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩)
    refine ⟨m0, ?_, ?_⟩
    · intro r
      have hj : idxB r ∈ Finset.univ.image idxB :=
        Finset.mem_image_of_mem idxB (Finset.mem_univ r)
      simp only [m0, hj, ↓reduceDIte]
      rw [hidxB_inj (Finset.mem_image.mp hj).choose_spec.2]
    · intro t
      have hj : idxR t ∉ Finset.univ.image idxB := (Finset.mem_sdiff.mp (eComp t).2).2
      simp only [m0, hj, ↓reduceDIte]
      have heq : (⟨idxR t, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩⟩ : {j // j ∈ compSet}) =
          eComp t := Subtype.ext rfl
      rw [heq, Equiv.symm_apply_apply]
  refine ⟨m, ?_, ?_⟩
  · intro j
    by_cases hj : j ∈ Finset.univ.image idxB
    · rcases Finset.mem_image.mp hj with ⟨r, _, rfl⟩
      rw [hm_idxB r]; exact hx_nz r
    · let t : Fin 2 := eComp.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩
      have hjt : j = idxR t := by
        dsimp [idxR, t]; rw [Equiv.apply_symm_apply]
      rw [hjt, hm_idxR t]; exact hy_nz t
  · intro s
    have hcomp_eq : compSet = Finset.univ.image idxR := by
      ext j
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hj
        refine ⟨eComp.symm ⟨j, hj⟩, ?_⟩
        dsimp [idxR]; rw [Equiv.apply_symm_apply]
      · rintro ⟨t, rfl⟩
        exact (eComp t).2
    have hsplit : (∑ j : Fin 5, (C s j : ZMod 4) * m j) =
        (∑ j ∈ compSet, (C s j : ZMod 4) * m j) +
        (∑ j ∈ Finset.univ.image idxB, (C s j : ZMod 4) * m j) :=
      (Finset.sum_sdiff (Finset.subset_univ (Finset.univ.image idxB))).symm
    rw [hsplit, hcomp_eq, add_comm]
    have hB_sum : (∑ j ∈ Finset.univ.image idxB, (C s j : ZMod 4) * m j) =
        ∑ r : Fin 3, B s r * x r := by
      rw [Finset.sum_image (fun r₁ _ r₂ _ h ↦ hidxB_inj h)]
      refine Finset.sum_congr rfl fun r _ ↦ by rw [hm_idxB r]; rfl
    have hR_sum : (∑ j ∈ Finset.univ.image idxR, (C s j : ZMod 4) * m j) =
        ∑ t : Fin 2, CR s t * y t := by
      rw [Finset.sum_image (fun t₁ _ t₂ _ h ↦ hidxR_inj h)]
      refine Finset.sum_congr rfl fun t _ ↦ by rw [hm_idxR t]; rfl
    rw [hB_sum, hR_sum, ← hBR]
    have hcancel : ∀ (B0 : Matrix (Fin 3) (Fin 3) (ZMod 4))
        (R0 : Matrix (Fin 3) (Fin 2) (ZMod 4)) (y0 : Fin 2 → ZMod 4),
        (∑ r : Fin 3, B0 s r * (-(∑ t : Fin 2, R0 r t * y0 t))) +
          (∑ t : Fin 2, (B0 * R0) s t * y0 t) = 0 := by
      intro B0 R0 y0
      simp only [Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]
      ring
    exact hcancel B R y

/-! ### Section 2: Character-Matrix Dichotomy on `𝕋^5` -/

/-- When `intMatVec C : ℤ^n → ℤ^d` is surjective, `charSubtorus C` is literally `ker_ℝ(C) + ℤ^n`. -/
lemma charSubtorus_eq_ker_add_int_of_surjective {d n : ℕ} {C : Fin d → Fin n → ℤ}
    (hsurj : Function.Surjective (intMatVec C)) :
    charSubtorus C =
      {x : Fin n → ℝ | ∃ (v : Fin n → ℝ) (z : Fin n → ℤ),
        (∀ s : Fin d, (∑ j : Fin n, (C s j : ℝ) * v j) = 0) ∧
        (∀ j : Fin n, x j = v j + (z j : ℝ))} := by
  ext x
  simp only [Set.mem_ofPred]
  constructor
  · intro hx
    choose m hm using hx
    rcases hsurj m with ⟨z, hz⟩
    refine ⟨fun j ↦ x j - (z j : ℝ), z, fun s ↦ ?_, fun j ↦ by ring⟩
    have hzs : intMatVec C z s = m s := congrArg (fun f ↦ f s) hz
    have hzsR : (∑ j : Fin n, (C s j : ℝ) * (z j : ℝ)) = (m s : ℝ) := by
      have : ((intMatVec C z s : ℤ) : ℝ) = (m s : ℝ) := by rw [hzs]
      dsimp [intMatVec] at this
      push_cast at this
      exact this
    calc
      ∑ j : Fin n, (C s j : ℝ) * (x j - (z j : ℝ))
        = (∑ j : Fin n, (C s j : ℝ) * x j) - ∑ j : Fin n, (C s j : ℝ) * (z j : ℝ) := by
          simp_rw [mul_sub]; exact Finset.sum_sub_distrib _ _
      _ = (m s : ℝ) - (m s : ℝ) := by rw [hm s, hzsR]
      _ = 0 := sub_self _
  · rintro ⟨v, z, hv, hxz⟩
    intro s
    refine ⟨intMatVec C z s, ?_⟩
    dsimp [intMatVec]
    push_cast
    calc
      ∑ j : Fin n, (C s j : ℝ) * x j
        = (∑ j : Fin n, (C s j : ℝ) * v j) + ∑ j : Fin n, (C s j : ℝ) * (z j : ℝ) := by
          simp_rw [hxz, mul_add]; exact Finset.sum_add_distrib
      _ = ∑ j : Fin n, (C s j : ℝ) * (z j : ℝ) := by rw [hv s, zero_add]

/-- Permuting columns of `C` by `σ : Fin n ≃ Fin n` yields a signed coordinate permutation of
`charSubtorus C`. -/
lemma isSignedCoordPerm_charSubtorus_perm {d n : ℕ} (C : Fin d → Fin n → ℤ) (σ : Fin n ≃ Fin n) :
    IsSignedCoordPerm (charSubtorus C) (charSubtorus (fun s i ↦ C s (σ i))) := by
  refine ⟨σ, fun _ ↦ 1, fun _ ↦ Or.inl rfl, ?_⟩
  ext x
  simp only [Set.mem_ofPred]
  constructor
  · intro hx s
    rcases hx s with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have hsum : (∑ i : Fin n, (C s (σ i) : ℝ) * signedPermVec σ (fun _ ↦ 1) x i) =
        ∑ j : Fin n, (C s j : ℝ) * x j := by
      refine Fintype.sum_equiv σ _ _ fun i ↦ ?_
      dsimp [signedPermVec]; ring
    rw [hsum, hz]
  · intro hx s
    rcases hx s with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have hsum : (∑ j : Fin n, (C s j : ℝ) * x j) =
        ∑ i : Fin n, (C s (σ i) : ℝ) * signedPermVec σ (fun _ ↦ 1) x i := by
      symm
      refine Fintype.sum_equiv σ _ _ fun i ↦ ?_
      dsimp [signedPermVec]; ring
    rw [hsum, hz]

/-- **Core `3 × 5` Surjective Character-Matrix Dichotomy**:
for every surjective integer matrix `C : Fin 3 → Fin 5 → ℤ` with no zero column and no standard
basis vector `e_j` in `row_span_ℚ(C)`, either there exists `x ∈ charSubtorus C` with
`∀ j : Fin 5, 1 / 4 ≤ distInt (x j)`, or `charSubtorus C` is a signed coordinate permutation of
`b2ExtSubtorus a b` for some `(a, b) ≠ (0, 0)`. -/
lemma charMatrix_five_dichotomy (C : Fin 3 → Fin 5 → ℤ)
    (hsurj : Function.Surjective (intMatVec C))
    (hnz_col : ∀ j : Fin 5, (fun s : Fin 3 ↦ C s j) ≠ 0)
    (hnot_unit : ∀ j : Fin 5,
      ¬ ∃ lam : Fin 3 → ℚ, ∀ l : Fin 5,
        (∑ s : Fin 3, lam s * (C s l : ℚ)) = if l = j then 1 else 0) :
    (∃ x ∈ charSubtorus C, ∀ j : Fin 5, 1 / 4 ≤ distInt (x j)) ∨
    (∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ IsSignedCoordPerm (charSubtorus C) (b2ExtSubtorus a b)) := by
  -- Reduction 1: Some column `C · j₀` is imprimitive (`|g| ≥ 2` along its saturated line):
  by_cases hred1 : ∃ j₀ : Fin 5,
      ∃ (bM : Basis (Fin 3) ℤ (Fin 3 → ℤ)) (g : ℤ),
        2 ≤ |g| ∧ (fun s : Fin 3 ↦ C s j₀) = g • bM 0
  · left
    rcases hred1 with ⟨j₀, bM, g, hg2, hj₀_eq⟩
    rcases dichotomy_along_basis (by norm_num : 0 < 4) C bM j₀.succAbove with
      ⟨x', hx'_dist, hx'_int⟩ | ⟨i_star, lam, hlam_b0, hlam_rest⟩
    · let C' : Fin 3 → Fin 5 → ℤ := fun r j ↦ bM.repr (fun s ↦ C s j) r
      have hC'j₀ : C' 0 j₀ = g ∧ C' 1 j₀ = 0 ∧ C' 2 j₀ = 0 := by
        dsimp [C']; rw [hj₀_eq, LinearEquiv.map_smul, bM.repr_self]; simp
      let θ : ℝ := ∑ i : Fin 4, (C' 0 (j₀.succAbove i) : ℝ) * x' i
      rcases exists_single_int_hit g hg2 θ with ⟨t, m₀, ht1, ht2, hit⟩
      let x : Fin 5 → ℝ := j₀.insertNth t x'
      have hxj₀ : x j₀ = t := Fin.insertNth_apply_same (α := fun _ ↦ ℝ) j₀ t x'
      have hx_rest : ∀ i : Fin 4, x (j₀.succAbove i) = x' i :=
        fun i ↦ Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) j₀ t x' i
      refine ⟨x, ?_, ?_⟩
      · rw [← charSubtorus_basisRepr_eq bM C]
        intro r
        change ∃ z : ℤ, (∑ j : Fin 5, (C' r j : ℝ) * x j) = (z : ℝ)
        rw [Fin.sum_univ_succAbove _ j₀]
        simp_rw [hxj₀, hx_rest]
        fin_cases r
        · refine ⟨m₀, ?_⟩
          change (C' 0 j₀ : ℝ) * t + θ = (m₀ : ℝ)
          rw [hC'j₀.1]; exact hit
        · rcases hx'_int 0 with ⟨z₁, hz₁⟩
          refine ⟨z₁, ?_⟩
          change (C' 1 j₀ : ℝ) * t + _ = (z₁ : ℝ)
          rw [hC'j₀.2.1]; push_cast; rw [zero_mul, zero_add]; exact hz₁
        · rcases hx'_int 1 with ⟨z₂, hz₂⟩
          refine ⟨z₂, ?_⟩
          change (C' 2 j₀ : ℝ) * t + _ = (z₂ : ℝ)
          rw [hC'j₀.2.2]; push_cast; rw [zero_mul, zero_add]; exact hz₂
      · intro j
        by_cases hj : j = j₀
        · rw [hj, hxj₀]; exact quarter_le_distInt_of_mem_Icc ht1 ht2
        · rcases Fin.exists_succAbove_eq hj with ⟨i, rfl⟩
          rw [hx_rest i]; exact hx'_dist i
    · exfalso
      apply hnot_unit (j₀.succAbove i_star)
      refine ⟨lam, fun l ↦ ?_⟩
      by_cases hl : l = j₀
      · subst hl
        have hne : l ≠ l.succAbove i_star := (Fin.succAbove_ne l i_star).symm
        simp only [hne, ↓reduceIte]
        have hcol : ∀ s : Fin 3, C s l = g * bM 0 s := fun s ↦ congrArg (fun f ↦ f s) hj₀_eq
        calc
          ∑ s : Fin 3, lam s * (C s l : ℚ)
            = (g : ℚ) * ∑ s : Fin 3, lam s * (bM 0 s : ℚ) := by
              simp_rw [hcol]; push_cast; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ ↦ by ring
          _ = 0 := by rw [hlam_b0, mul_zero]
      · rcases Fin.exists_succAbove_eq hl with ⟨i, rfl⟩
        rw [hlam_rest i]
        simp [(Fin.succAbove_right_injective (p := j₀)).eq_iff]
  -- Reduction 2: Two distinct columns `j₁ ≠ j₂` are `ℚ`-proportional:
  · by_cases hred2 : ∃ (j₁ j₂ : Fin 5) (q : ℚ),
        j₁ ≠ j₂ ∧ ∀ s : Fin 3, (C s j₂ : ℚ) = q * (C s j₁ : ℚ)
    · left
      rcases hred2 with ⟨j₁, j₂, q, hj₁₂, hpropQ⟩
      rcases exists_basis_along_vector (fun s ↦ C s j₁) (hnz_col j₁) with
        ⟨bM, a, ha_nz, hcol₁_eq, hNw⟩
      rcases hNw (fun s ↦ C s j₂) ⟨q, hpropQ⟩ with ⟨b, hcol₂_eq⟩
      have hb_nz : b ≠ 0 := by
        intro h0; rw [h0, zero_smul] at hcol₂_eq; exact hnz_col j₂ hcol₂_eq
      rcases Fin.exists_succAbove_eq hj₁₂.symm with ⟨j₂', hj₂'_eq⟩
      let ι : Fin 3 → Fin 5 := fun i ↦ j₁.succAbove (j₂'.succAbove i)
      rcases dichotomy_along_basis (by norm_num : 0 < 3) C bM ι with
        ⟨x', hx'_dist, hx'_int⟩ | ⟨i_star, lam, hlam_b0, hlam_rest⟩
      · let C' : Fin 3 → Fin 5 → ℤ := fun r j ↦ bM.repr (fun s ↦ C s j) r
        have hC'₁ : C' 0 j₁ = a ∧ C' 1 j₁ = 0 ∧ C' 2 j₁ = 0 := by
          dsimp [C']; rw [hcol₁_eq, LinearEquiv.map_smul, bM.repr_self]; simp
        have hC'₂ : C' 0 j₂ = b ∧ C' 1 j₂ = 0 ∧ C' 2 j₂ = 0 := by
          dsimp [C']; rw [hcol₂_eq, LinearEquiv.map_smul, bM.repr_self]; simp
        let θ : ℝ := ∑ i : Fin 3, (C' 0 (ι i) : ℝ) * x' i
        rcases exists_pair_int_hit a b ha_nz hb_nz θ with
          ⟨t₁, t₂, m₀, ht₁1, ht₁2, ht₂1, ht₂2, hit⟩
        let x : Fin 5 → ℝ := j₁.insertNth t₁ (j₂'.insertNth t₂ x')
        have hxj₁ : x j₁ = t₁ := Fin.insertNth_apply_same (α := fun _ ↦ ℝ) j₁ _ _
        have hxj₂ : x j₂ = t₂ := by
          rw [← hj₂'_eq]; dsimp [x]
          rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ),
            Fin.insertNth_apply_same (α := fun _ ↦ ℝ)]
        have hx_ι : ∀ i : Fin 3, x (ι i) = x' i := fun i ↦ by
          dsimp [x, ι]
          rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ),
            Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ)]
        refine ⟨x, ?_, ?_⟩
        · rw [← charSubtorus_basisRepr_eq bM C]
          intro r
          change ∃ z : ℤ, (∑ j : Fin 5, (C' r j : ℝ) * x j) = (z : ℝ)
          rw [Fin.sum_univ_succAbove _ j₁, Fin.sum_univ_succAbove _ j₂', hj₂'_eq]
          change ∃ z : ℤ, (C' r j₁ : ℝ) * x j₁ + ((C' r j₂ : ℝ) * x j₂ +
            ∑ i : Fin 3, (C' r (ι i) : ℝ) * x (ι i)) = (z : ℝ)
          simp_rw [hxj₁, hxj₂, hx_ι]
          fin_cases r
          · refine ⟨m₀, ?_⟩
            change (C' 0 j₁ : ℝ) * t₁ + ((C' 0 j₂ : ℝ) * t₂ + θ) = (m₀ : ℝ)
            rw [hC'₁.1, hC'₂.1]; linarith
          · rcases hx'_int 0 with ⟨z₁, hz₁⟩
            refine ⟨z₁, ?_⟩
            change (C' 1 j₁ : ℝ) * t₁ + ((C' 1 j₂ : ℝ) * t₂ + _) = (z₁ : ℝ)
            rw [hC'₁.2.1, hC'₂.2.1]; push_cast; rw [zero_mul, zero_mul, zero_add, zero_add]
            exact hz₁
          · rcases hx'_int 1 with ⟨z₂, hz₂⟩
            refine ⟨z₂, ?_⟩
            change (C' 2 j₁ : ℝ) * t₁ + ((C' 2 j₂ : ℝ) * t₂ + _) = (z₂ : ℝ)
            rw [hC'₁.2.2, hC'₂.2.2]; push_cast; rw [zero_mul, zero_mul, zero_add, zero_add]
            exact hz₂
        · intro j
          by_cases hj1 : j = j₁
          · rw [hj1, hxj₁]; exact quarter_le_distInt_of_mem_Icc ht₁1 ht₁2
          · rcases Fin.exists_succAbove_eq hj1 with ⟨k, rfl⟩
            by_cases hk2 : k = j₂'
            · rw [hk2, hj₂'_eq, hxj₂]; exact quarter_le_distInt_of_mem_Icc ht₂1 ht₂2
            · rcases Fin.exists_succAbove_eq hk2 with ⟨i, rfl⟩
              change 1 / 4 ≤ distInt (x (ι i))
              rw [hx_ι i]; exact hx'_dist i
      · exfalso
        apply hnot_unit (ι i_star)
        refine ⟨lam, fun l ↦ ?_⟩
        by_cases hl1 : l = j₁
        · subst hl1
          have hne : l ≠ ι i_star := (Fin.succAbove_ne l _).symm
          simp only [hne, ↓reduceIte]
          have hcol : ∀ s : Fin 3, C s l = a * bM 0 s := fun s ↦ congrArg (fun f ↦ f s) hcol₁_eq
          calc
            ∑ s : Fin 3, lam s * (C s l : ℚ)
              = (a : ℚ) * ∑ s : Fin 3, lam s * (bM 0 s : ℚ) := by
                simp_rw [hcol]; push_cast; rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun s _ ↦ by ring
            _ = 0 := by rw [hlam_b0, mul_zero]
        · rcases Fin.exists_succAbove_eq hl1 with ⟨k, rfl⟩
          by_cases hk2 : k = j₂'
          · subst hk2
            have hne : j₁.succAbove k ≠ ι i_star := fun h ↦
              (Fin.succAbove_ne k i_star) ((Fin.succAbove_right_injective (p := j₁)) h).symm
            simp only [hne, ↓reduceIte]
            rw [hj₂'_eq]
            have hcol : ∀ s : Fin 3, C s j₂ = b * bM 0 s := fun s ↦ congrArg (fun f ↦ f s) hcol₂_eq
            calc
              ∑ s : Fin 3, lam s * (C s j₂ : ℚ)
                = (b : ℚ) * ∑ s : Fin 3, lam s * (bM 0 s : ℚ) := by
                  simp_rw [hcol]; push_cast; rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun s _ ↦ by ring
              _ = 0 := by rw [hlam_b0, mul_zero]
          · rcases Fin.exists_succAbove_eq hk2 with ⟨i, rfl⟩
            change (∑ s : Fin 3, lam s * (C s (ι i) : ℚ)) = if ι i = ι i_star then 1 else 0
            rw [hlam_rest i]
            have hinj_ι : Function.Injective ι :=
              (Fin.succAbove_right_injective (p := j₁)).comp
                (Fin.succAbove_right_injective (p := j₂'))
            simp [hinj_ι.eq_iff]
    -- All 5 columns are nonzero mod `2` and pairwise `ℚ`-linearly independent:
    · have hcol2_nz : ∀ j : Fin 5, (fun s : Fin 3 ↦ (C s j : ZMod 2)) ≠ 0 := by
        intro j h0
        apply hred1
        rcases exists_basis_along_vector (fun s ↦ C s j) (hnz_col j) with
          ⟨bM, g, hg_nz, hj_eq, hNw⟩
        have hdvd2 : ∀ s : Fin 3, (2 : ℤ) ∣ C s j := fun s ↦
          (ZMod.intCast_zmod_eq_zero_iff_dvd (C s j) 2).mp (congrArg (fun f ↦ f s) h0)
        let half : Fin 3 → ℤ := fun s ↦ C s j / 2
        have hhalf_mul : ∀ s : Fin 3, C s j = 2 * half s := fun s ↦
          (Int.mul_ediv_cancel' (hdvd2 s)).symm
        rcases hNw half ⟨1 / 2, fun s ↦ by
          have hs : (C s j : ℚ) = 2 * (half s : ℚ) := by exact_mod_cast hhalf_mul s
          linarith⟩ with ⟨k, hk_eq⟩
        have hg_2k : g = 2 * k := by
          have hvec : g • bM 0 = (2 * k) • bM 0 := by
            ext s
            have h1 : C s j = g * bM 0 s := congrArg (fun f ↦ f s) hj_eq
            have h2 : half s = k * bM 0 s := congrArg (fun f ↦ f s) hk_eq
            change g * bM 0 s = (2 * k) * bM 0 s
            linarith [hhalf_mul s]
          have hrepr := congrArg (fun v ↦ bM.repr v 0) hvec
          rw [LinearEquiv.map_smul, LinearEquiv.map_smul, bM.repr_self] at hrepr
          simpa using hrepr
        have hk_nz : k ≠ 0 := fun hk0 ↦ hg_nz (by omega)
        have habs : 2 ≤ |g| := by
          rw [hg_2k, abs_mul]; norm_num; exact Int.one_le_abs hk_nz
        exact ⟨j, bM, g, habs, hj_eq⟩
      by_cases hcase1 : ∃ j₁ j₂ : Fin 5,
          j₁ ≠ j₂ ∧ (fun s : Fin 3 ↦ (C s j₁ : ZMod 2)) = (fun s : Fin 3 ↦ (C s j₂ : ZMod 2))
      · -- Case 1: Mod-2 collision `col2 j₁ = col2 j₂` (`j₁ ≠ j₂`):
        rcases hcase1 with ⟨j₁, j₂, hj₁₂, hmod2⟩
        have hsum_even : ∀ s : Fin 3, (2 : ℤ) ∣ (C s j₁ + C s j₂) := by
          intro s
          refine (ZMod.intCast_zmod_eq_zero_iff_dvd (C s j₁ + C s j₂) 2).mp ?_
          push_cast
          have hs : (C s j₁ : ZMod 2) = (C s j₂ : ZMod 2) := congrArg (fun f ↦ f s) hmod2
          rw [hs]
          have h2 : (C s j₂ : ZMod 2) + (C s j₂ : ZMod 2) = (2 : ZMod 2) * (C s j₂ : ZMod 2) := by ring
          have h20 : (2 : ZMod 2) = 0 := rfl
          rw [h2, h20, zero_mul]
        have hdiff_even : ∀ s : Fin 3, (2 : ℤ) ∣ (C s j₁ - C s j₂) := by
          intro s
          refine (ZMod.intCast_zmod_eq_zero_iff_dvd (C s j₁ - C s j₂) 2).mp ?_
          push_cast
          have hs : (C s j₁ : ZMod 2) = (C s j₂ : ZMod 2) := congrArg (fun f ↦ f s) hmod2
          rw [hs, sub_self]
        let uPlus : Fin 3 → ℤ := fun s ↦ (C s j₁ + C s j₂) / 2
        let uMinus : Fin 3 → ℤ := fun s ↦ (C s j₁ - C s j₂) / 2
        have huPlus_mul : ∀ s : Fin 3, 2 * uPlus s = C s j₁ + C s j₂ := fun s ↦
          Int.mul_ediv_cancel' (hsum_even s)
        have huMinus_mul : ∀ s : Fin 3, 2 * uMinus s = C s j₁ - C s j₂ := fun s ↦
          Int.mul_ediv_cancel' (hdiff_even s)
        have huPlus_nz : uPlus ≠ 0 := by
          intro h0; apply hred2
          refine ⟨j₁, j₂, -1, hj₁₂, fun s ↦ ?_⟩
          have hs : uPlus s = 0 := congrArg (fun f ↦ f s) h0
          have h2 := huPlus_mul s; rw [hs, mul_zero] at h2
          have hQ : (C s j₂ : ℚ) = -(C s j₁ : ℚ) := by exact_mod_cast (by omega : C s j₂ = -C s j₁)
          linarith
        have huMinus_nz : uMinus ≠ 0 := by
          intro h0; apply hred2
          refine ⟨j₁, j₂, 1, hj₁₂, fun s ↦ ?_⟩
          have hs : uMinus s = 0 := congrArg (fun f ↦ f s) h0
          have h2 := huMinus_mul s; rw [hs, mul_zero] at h2
          have hQ : (C s j₂ : ℚ) = (C s j₁ : ℚ) := by exact_mod_cast (by omega : C s j₂ = C s j₁)
          linarith
        rcases exists_basis_along_vector uPlus huPlus_nz with ⟨bM_p, gp, hgp_nz, hup_eq, _⟩
        rcases exists_basis_along_vector uMinus huMinus_nz with ⟨bM_m, gm, hgm_nz, hum_eq, _⟩
        rcases Fin.exists_succAbove_eq hj₁₂.symm with ⟨j₂', hj₂'_eq⟩
        let ι : Fin 3 → Fin 5 := fun i ↦ j₁.succAbove (j₂'.succAbove i)
        have hinj_ι : Function.Injective ι :=
          (Fin.succAbove_right_injective (p := j₁)).comp
            (Fin.succAbove_right_injective (p := j₂'))
        rcases dichotomy_along_basis (by norm_num : 0 < 3) C bM_p ι with
          ⟨x', hx'_dist, hx'_int⟩ | ⟨ip, lamp, hlamp_b0, hlamp_rest⟩
        · -- Plus-diagonal lift succeeds:
          left
          let C' : Fin 3 → Fin 5 → ℤ := fun r j ↦ bM_p.repr (fun s ↦ C s j) r
          have hup_repr : bM_p.repr uPlus 0 = gp ∧ bM_p.repr uPlus 1 = 0 ∧ bM_p.repr uPlus 2 = 0 := by
            rw [hup_eq, LinearEquiv.map_smul, bM_p.repr_self]; simp
          have hsum_C' : ∀ r : Fin 3, C' r j₁ + C' r j₂ = 2 * bM_p.repr uPlus r := by
            intro r
            have hvec : (fun s ↦ C s j₁) + (fun s ↦ C s j₂) = (2 : ℤ) • uPlus := by
              ext s; exact (huPlus_mul s).symm
            have h := congrArg (fun v ↦ bM_p.repr v r) hvec
            rw [map_add, LinearEquiv.map_smul] at h
            simpa [C'] using h
          let θ : ℝ := (gp : ℝ) + ∑ i : Fin 3, (C' 0 (ι i) : ℝ) * x' i
          rcases exists_diag_int_hit gp hgp_nz θ with ⟨z, m₀, hz1, hz2, hit⟩
          let t : ℝ := 1 / 2 + z / 2
          have ht1 : 1 / 4 ≤ t := by dsimp [t]; linarith
          have ht2 : t ≤ 3 / 4 := by dsimp [t]; linarith
          let x : Fin 5 → ℝ := j₁.insertNth t (j₂'.insertNth t x')
          have hxj₁ : x j₁ = t := Fin.insertNth_apply_same (α := fun _ ↦ ℝ) j₁ _ _
          have hxj₂ : x j₂ = t := by
            rw [← hj₂'_eq]; dsimp [x]
            rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ),
              Fin.insertNth_apply_same (α := fun _ ↦ ℝ)]
          have hx_ι : ∀ i : Fin 3, x (ι i) = x' i := fun i ↦ by
            dsimp [x, ι]
            rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ),
              Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ)]
          refine ⟨x, ?_, ?_⟩
          · rw [← charSubtorus_basisRepr_eq bM_p C]
            intro r
            change ∃ z_int : ℤ, (∑ j : Fin 5, (C' r j : ℝ) * x j) = (z_int : ℝ)
            rw [Fin.sum_univ_succAbove _ j₁, Fin.sum_univ_succAbove _ j₂', hj₂'_eq]
            change ∃ z_int : ℤ, (C' r j₁ : ℝ) * x j₁ + ((C' r j₂ : ℝ) * x j₂ +
              ∑ i : Fin 3, (C' r (ι i) : ℝ) * x (ι i)) = (z_int : ℝ)
            simp_rw [hxj₁, hxj₂, hx_ι]
            have hpair : (C' r j₁ : ℝ) * t + (C' r j₂ : ℝ) * t =
                ((bM_p.repr uPlus r : ℤ) : ℝ) * (1 + z) := by
              have hR : (C' r j₁ : ℝ) + (C' r j₂ : ℝ) = 2 * ((bM_p.repr uPlus r : ℤ) : ℝ) := by
                exact_mod_cast hsum_C' r
              dsimp [t]
              calc
                (C' r j₁ : ℝ) * (1 / 2 + z / 2) + (C' r j₂ : ℝ) * (1 / 2 + z / 2)
                  = ((C' r j₁ : ℝ) + (C' r j₂ : ℝ)) * ((1 + z) / 2) := by ring
                _ = ((bM_p.repr uPlus r : ℤ) : ℝ) * (1 + z) := by rw [hR]; ring
            fin_cases r
            · refine ⟨m₀, ?_⟩
              change (C' 0 j₁ : ℝ) * t + (C' 0 j₂ : ℝ) * t =
                ((bM_p.repr uPlus 0 : ℤ) : ℝ) * (1 + z) at hpair
              change (C' 0 j₁ : ℝ) * t + ((C' 0 j₂ : ℝ) * t +
                ∑ i : Fin 3, (C' 0 (ι i) : ℝ) * x' i) = (m₀ : ℝ)
              rw [hup_repr.1] at hpair; dsimp [θ] at hit; linarith
            · rcases hx'_int 0 with ⟨z₁, hz₁⟩
              refine ⟨z₁, ?_⟩
              change (C' 1 j₁ : ℝ) * t + (C' 1 j₂ : ℝ) * t =
                ((bM_p.repr uPlus 1 : ℤ) : ℝ) * (1 + z) at hpair
              change (C' 1 j₁ : ℝ) * t + ((C' 1 j₂ : ℝ) * t +
                ∑ i : Fin 3, (C' 1 (ι i) : ℝ) * x' i) = (z₁ : ℝ)
              rw [hup_repr.2.1] at hpair; push_cast at hpair
              have hz₁' : ∑ i : Fin 3, (C' 1 (ι i) : ℝ) * x' i = (z₁ : ℝ) := hz₁
              linarith
            · rcases hx'_int 1 with ⟨z₂, hz₂⟩
              refine ⟨z₂, ?_⟩
              change (C' 2 j₁ : ℝ) * t + (C' 2 j₂ : ℝ) * t =
                ((bM_p.repr uPlus 2 : ℤ) : ℝ) * (1 + z) at hpair
              change (C' 2 j₁ : ℝ) * t + ((C' 2 j₂ : ℝ) * t +
                ∑ i : Fin 3, (C' 2 (ι i) : ℝ) * x' i) = (z₂ : ℝ)
              rw [hup_repr.2.2] at hpair; push_cast at hpair
              have hz₂' : ∑ i : Fin 3, (C' 2 (ι i) : ℝ) * x' i = (z₂ : ℝ) := hz₂
              linarith
          · intro j
            by_cases hj1 : j = j₁
            · rw [hj1, hxj₁]; exact quarter_le_distInt_of_mem_Icc ht1 ht2
            · rcases Fin.exists_succAbove_eq hj1 with ⟨k, rfl⟩
              by_cases hk2 : k = j₂'
              · rw [hk2, hj₂'_eq, hxj₂]; exact quarter_le_distInt_of_mem_Icc ht1 ht2
              · rcases Fin.exists_succAbove_eq hk2 with ⟨i, rfl⟩
                change 1 / 4 ≤ distInt (x (ι i))
                rw [hx_ι i]; exact hx'_dist i
        · rcases dichotomy_along_basis (by norm_num : 0 < 3) C bM_m ι with
            ⟨x', hx'_dist, hx'_int⟩ | ⟨im, lamm, hlamm_b0, hlamm_rest⟩
          · -- Minus-diagonal lift succeeds:
            left
            let C' : Fin 3 → Fin 5 → ℤ := fun r j ↦ bM_m.repr (fun s ↦ C s j) r
            have hum_repr :
                bM_m.repr uMinus 0 = gm ∧ bM_m.repr uMinus 1 = 0 ∧ bM_m.repr uMinus 2 = 0 := by
              rw [hum_eq, LinearEquiv.map_smul, bM_m.repr_self]; simp
            have hsum_C' : ∀ r : Fin 3, C' r j₁ + C' r j₂ = 2 * bM_m.repr uPlus r := by
              intro r
              have hvec : (fun s ↦ C s j₁) + (fun s ↦ C s j₂) = (2 : ℤ) • uPlus := by
                ext s; exact (huPlus_mul s).symm
              have h := congrArg (fun v ↦ bM_m.repr v r) hvec
              rw [map_add, LinearEquiv.map_smul] at h
              simpa [C'] using h
            have hdiff_C' : ∀ r : Fin 3, C' r j₁ - C' r j₂ = 2 * bM_m.repr uMinus r := by
              intro r
              have hvec : (fun s ↦ C s j₁) - (fun s ↦ C s j₂) = (2 : ℤ) • uMinus := by
                ext s; exact (huMinus_mul s).symm
              have h := congrArg (fun v ↦ bM_m.repr v r) hvec
              rw [map_sub, LinearEquiv.map_smul] at h
              simpa [C'] using h
            let θ : ℝ := ((bM_m.repr uPlus 0 : ℤ) : ℝ) +
              ∑ i : Fin 3, (C' 0 (ι i) : ℝ) * x' i
            rcases exists_diag_int_hit gm hgm_nz θ with ⟨z, m₀, hz1, hz2, hit⟩
            let t₁ : ℝ := 1 / 2 + z / 2
            let t₂ : ℝ := 1 / 2 - z / 2
            have ht₁1 : 1 / 4 ≤ t₁ := by dsimp [t₁]; linarith
            have ht₁2 : t₁ ≤ 3 / 4 := by dsimp [t₁]; linarith
            have ht₂1 : 1 / 4 ≤ t₂ := by dsimp [t₂]; linarith
            have ht₂2 : t₂ ≤ 3 / 4 := by dsimp [t₂]; linarith
            let x : Fin 5 → ℝ := j₁.insertNth t₁ (j₂'.insertNth t₂ x')
            have hxj₁ : x j₁ = t₁ := Fin.insertNth_apply_same (α := fun _ ↦ ℝ) j₁ _ _
            have hxj₂ : x j₂ = t₂ := by
              rw [← hj₂'_eq]; dsimp [x]
              rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ),
                Fin.insertNth_apply_same (α := fun _ ↦ ℝ)]
            have hx_ι : ∀ i : Fin 3, x (ι i) = x' i := fun i ↦ by
              dsimp [x, ι]
              rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ),
                Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ)]
            refine ⟨x, ?_, ?_⟩
            · rw [← charSubtorus_basisRepr_eq bM_m C]
              intro r
              change ∃ z_int : ℤ, (∑ j : Fin 5, (C' r j : ℝ) * x j) = (z_int : ℝ)
              rw [Fin.sum_univ_succAbove _ j₁, Fin.sum_univ_succAbove _ j₂', hj₂'_eq]
              change ∃ z_int : ℤ, (C' r j₁ : ℝ) * x j₁ + ((C' r j₂ : ℝ) * x j₂ +
                ∑ i : Fin 3, (C' r (ι i) : ℝ) * x (ι i)) = (z_int : ℝ)
              simp_rw [hxj₁, hxj₂, hx_ι]
              have hpair : (C' r j₁ : ℝ) * t₁ + (C' r j₂ : ℝ) * t₂ =
                  ((bM_m.repr uPlus r : ℤ) : ℝ) + ((bM_m.repr uMinus r : ℤ) : ℝ) * z := by
                have hS : (C' r j₁ : ℝ) + (C' r j₂ : ℝ) = 2 * ((bM_m.repr uPlus r : ℤ) : ℝ) := by
                  exact_mod_cast hsum_C' r
                have hD : (C' r j₁ : ℝ) - (C' r j₂ : ℝ) = 2 * ((bM_m.repr uMinus r : ℤ) : ℝ) := by
                  exact_mod_cast hdiff_C' r
                dsimp [t₁, t₂]
                calc
                  (C' r j₁ : ℝ) * (1 / 2 + z / 2) + (C' r j₂ : ℝ) * (1 / 2 - z / 2)
                    = ((C' r j₁ : ℝ) + (C' r j₂ : ℝ)) / 2 +
                      (((C' r j₁ : ℝ) - (C' r j₂ : ℝ)) / 2) * z := by ring
                  _ = ((bM_m.repr uPlus r : ℤ) : ℝ) + ((bM_m.repr uMinus r : ℤ) : ℝ) * z := by
                      rw [hS, hD]; ring
              fin_cases r
              · refine ⟨m₀, ?_⟩
                change (C' 0 j₁ : ℝ) * t₁ + (C' 0 j₂ : ℝ) * t₂ =
                  ((bM_m.repr uPlus 0 : ℤ) : ℝ) + ((bM_m.repr uMinus 0 : ℤ) : ℝ) * z at hpair
                change (C' 0 j₁ : ℝ) * t₁ + ((C' 0 j₂ : ℝ) * t₂ +
                  ∑ i : Fin 3, (C' 0 (ι i) : ℝ) * x' i) = (m₀ : ℝ)
                rw [hum_repr.1] at hpair; dsimp [θ] at hit; linarith
              · rcases hx'_int 0 with ⟨z₁, hz₁⟩
                refine ⟨bM_m.repr uPlus 1 + z₁, ?_⟩
                change (C' 1 j₁ : ℝ) * t₁ + (C' 1 j₂ : ℝ) * t₂ =
                  ((bM_m.repr uPlus 1 : ℤ) : ℝ) + ((bM_m.repr uMinus 1 : ℤ) : ℝ) * z at hpair
                change (C' 1 j₁ : ℝ) * t₁ + ((C' 1 j₂ : ℝ) * t₂ +
                  ∑ i : Fin 3, (C' 1 (ι i) : ℝ) * x' i) =
                  (((bM_m.repr uPlus 1 + z₁ : ℤ)) : ℝ)
                rw [hum_repr.2.1] at hpair; push_cast at hpair ⊢
                have hz₁' : ∑ i : Fin 3, (C' 1 (ι i) : ℝ) * x' i = (z₁ : ℝ) := hz₁
                linarith
              · rcases hx'_int 1 with ⟨z₂, hz₂⟩
                refine ⟨bM_m.repr uPlus 2 + z₂, ?_⟩
                change (C' 2 j₁ : ℝ) * t₁ + (C' 2 j₂ : ℝ) * t₂ =
                  ((bM_m.repr uPlus 2 : ℤ) : ℝ) + ((bM_m.repr uMinus 2 : ℤ) : ℝ) * z at hpair
                change (C' 2 j₁ : ℝ) * t₁ + ((C' 2 j₂ : ℝ) * t₂ +
                  ∑ i : Fin 3, (C' 2 (ι i) : ℝ) * x' i) =
                  (((bM_m.repr uPlus 2 + z₂ : ℤ)) : ℝ)
                rw [hum_repr.2.2] at hpair; push_cast at hpair ⊢
                have hz₂' : ∑ i : Fin 3, (C' 2 (ι i) : ℝ) * x' i = (z₂ : ℝ) := hz₂
                linarith
            · intro j
              by_cases hj1 : j = j₁
              · rw [hj1, hxj₁]; exact quarter_le_distInt_of_mem_Icc ht₁1 ht₁2
              · rcases Fin.exists_succAbove_eq hj1 with ⟨k, rfl⟩
                by_cases hk2 : k = j₂'
                · rw [hk2, hj₂'_eq, hxj₂]; exact quarter_le_distInt_of_mem_Icc ht₂1 ht₂2
                · rcases Fin.exists_succAbove_eq hk2 with ⟨i, rfl⟩
                  change 1 / 4 ≤ distInt (x (ι i))
                  rw [hx_ι i]; exact hx'_dist i
          · -- Both `bM_p` and `bM_m` hit the Right branch (`ip` and `im` in `Fin 3`):
            have hlamp_up : (∑ s : Fin 3, lamp s * (uPlus s : ℚ)) = 0 := by
              have hcol : ∀ s : Fin 3, uPlus s = gp * bM_p 0 s :=
                fun s ↦ congrArg (fun f ↦ f s) hup_eq
              calc
                ∑ s : Fin 3, lamp s * (uPlus s : ℚ)
                  = (gp : ℚ) * ∑ s : Fin 3, lamp s * (bM_p 0 s : ℚ) := by
                    simp_rw [hcol]; push_cast; rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun s _ ↦ by ring
                _ = 0 := by rw [hlamp_b0, mul_zero]
            have hlamm_um : (∑ s : Fin 3, lamm s * (uMinus s : ℚ)) = 0 := by
              have hcol : ∀ s : Fin 3, uMinus s = gm * bM_m 0 s :=
                fun s ↦ congrArg (fun f ↦ f s) hum_eq
              calc
                ∑ s : Fin 3, lamm s * (uMinus s : ℚ)
                  = (gm : ℚ) * ∑ s : Fin 3, lamm s * (bM_m 0 s : ℚ) := by
                    simp_rw [hcol]; push_cast; rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun s _ ↦ by ring
                _ = 0 := by rw [hlamm_b0, mul_zero]
            by_cases hipm : ip = im
            · -- `ip = im`: the remaining `2` indices `{p, q} = Fin 3 \ {ip}` force `lamm = c • lamp`,
              -- contradicting `hnot_unit (ι ip)`:
              exfalso
              subst hipm
              have hex_pq : ∃ p q : Fin 3, p ≠ ip ∧ q ≠ ip ∧ p ≠ q := by
                fin_cases ip <;> decide
              rcases hex_pq with ⟨p, q, hp_ne_ip, hq_ne_ip, hpq⟩
              let colQ : Fin 5 → (Fin 3 → ℚ) := fun j s ↦ (C s j : ℚ)
              let v : Fin 3 → (Fin 3 → ℚ) := ![colQ (ι p), colQ (ι q), colQ (ι ip)]
              have hv_li : LinearIndependent ℚ v := by
                rw [Fintype.linearIndependent_iff]
                intro a ha
                have ha2 : a 2 = 0 := by
                  have hdot : ∑ s : Fin 3, lamp s * (∑ r : Fin 3, a r * v r s) = 0 := by
                    have h0 : ∀ s : Fin 3, ∑ r : Fin 3, a r * v r s = 0 := fun s ↦ by
                      simpa using congrArg (fun f ↦ f s) ha
                    simp [h0]
                  have hexp : ∑ s : Fin 3, lamp s * (∑ r : Fin 3, a r * v r s) =
                      ∑ r : Fin 3, a r * (∑ s : Fin 3, lamp s * v r s) := by
                    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun r _ ↦
                      Finset.sum_congr rfl fun s _ ↦ by ring
                  rw [hexp, Fin.sum_univ_three] at hdot
                  have hv0 : ∑ s : Fin 3, lamp s * v 0 s = 0 := by
                    simpa [v, colQ, hp_ne_ip] using hlamp_rest p
                  have hv1 : ∑ s : Fin 3, lamp s * v 1 s = 0 := by
                    simpa [v, colQ, hq_ne_ip] using hlamp_rest q
                  have hv2 : ∑ s : Fin 3, lamp s * v 2 s = 1 := by
                    simpa [v, colQ] using hlamp_rest ip
                  rw [hv0, hv1, hv2] at hdot; linarith
                have ha1 : a 1 = 0 := by
                  by_contra ha1_nz
                  apply hred2
                  refine ⟨ι p, ι q, -a 0 / a 1, hinj_ι.ne hpq, fun s ↦ ?_⟩
                  have hs : a 0 * colQ (ι p) s + a 1 * colQ (ι q) s + a 2 * colQ (ι ip) s = 0 := by
                    simpa [Fin.sum_univ_three, v] using congrArg (fun f ↦ f s) ha
                  rw [ha2, zero_mul, add_zero] at hs
                  have hmul : a 1 * colQ (ι q) s = (-a 0) * colQ (ι p) s := by linarith
                  calc
                    colQ (ι q) s = (a 1 * colQ (ι q) s) / a 1 :=
                      (mul_div_cancel_left₀ _ ha1_nz).symm
                    _ = (-a 0 / a 1) * colQ (ι p) s := by rw [hmul, div_mul_eq_mul_div]
                have ha0 : a 0 = 0 := by
                  by_contra ha0_nz
                  apply hnz_col (ι p)
                  ext s
                  have hs : a 0 * colQ (ι p) s + a 1 * colQ (ι q) s + a 2 * colQ (ι ip) s = 0 := by
                    simpa [Fin.sum_univ_three, v] using congrArg (fun f ↦ f s) ha
                  simp only [ha1, ha2, zero_mul, add_zero] at hs
                  have h0Q : (C s (ι p) : ℚ) = 0 := (mul_eq_zero.mp hs).resolve_left ha0_nz
                  exact_mod_cast h0Q
                intro r; fin_cases r <;> assumption
              have hv_top : Submodule.span ℚ (Set.range v) = ⊤ := by
                apply Submodule.eq_top_of_finrank_eq
                have h1 : Module.finrank ℚ (Submodule.span ℚ (Set.range v)) = 3 := by
                  simpa using finrank_span_eq_card hv_li
                have h2 : Module.finrank ℚ (Fin 3 → ℚ) = 3 := by simp
                omega
              let c : ℚ := ∑ s : Fin 3, lamm s * v 2 s
              have hlamm_eq : ∀ w : Fin 3 → ℚ,
                  (∑ s : Fin 3, lamm s * w s) = c * (∑ s : Fin 3, lamp s * w s) := by
                intro w
                have hw_mem : w ∈ Submodule.span ℚ (Set.range v) := by rw [hv_top]; trivial
                rw [Submodule.mem_span_range_iff_exists_fun] at hw_mem
                rcases hw_mem with ⟨αv, rfl⟩
                have hL : (∑ s : Fin 3, lamm s * (∑ r : Fin 3, αv r • v r) s) =
                    ∑ r : Fin 3, αv r * (∑ s : Fin 3, lamm s * v r s) := by
                  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
                  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun r _ ↦
                    Finset.sum_congr rfl fun s _ ↦ by ring
                have hR : (∑ s : Fin 3, lamp s * (∑ r : Fin 3, αv r • v r) s) =
                    ∑ r : Fin 3, αv r * (∑ s : Fin 3, lamp s * v r s) := by
                  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
                  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun r _ ↦
                    Finset.sum_congr rfl fun s _ ↦ by ring
                have hm0 : ∑ s : Fin 3, lamm s * v 0 s = 0 := by
                  simpa [v, colQ, hp_ne_ip] using hlamm_rest p
                have hm1 : ∑ s : Fin 3, lamm s * v 1 s = 0 := by
                  simpa [v, colQ, hq_ne_ip] using hlamm_rest q
                have hp0 : ∑ s : Fin 3, lamp s * v 0 s = 0 := by
                  simpa [v, colQ, hp_ne_ip] using hlamp_rest p
                have hp1 : ∑ s : Fin 3, lamp s * v 1 s = 0 := by
                  simpa [v, colQ, hq_ne_ip] using hlamp_rest q
                have hp2 : ∑ s : Fin 3, lamp s * v 2 s = 1 := by
                  simpa [v, colQ] using hlamp_rest ip
                rw [hL, hR,
                  Fin.sum_univ_three (fun r : Fin 3 ↦ αv r * ∑ s : Fin 3, lamm s * v r s),
                  Fin.sum_univ_three (fun r : Fin 3 ↦ αv r * ∑ s : Fin 3, lamp s * v r s),
                  hm0, hm1, hp0, hp1, hp2]
                dsimp [c]; ring
              have hc_nz : c ≠ 0 := by
                intro hc0
                have h1 := hlamm_rest ip
                simp only [↓reduceIte] at h1
                have h2 := hlamm_eq (colQ (ι ip))
                rw [hc0, zero_mul] at h2
                dsimp [colQ] at h2; linarith
              have hlamp_um : (∑ s : Fin 3, lamp s * (uMinus s : ℚ)) = 0 := by
                have h := hlamm_eq (fun s ↦ (uMinus s : ℚ))
                rw [hlamm_um] at h
                exact (mul_eq_zero.mp h.symm).resolve_left hc_nz
              have hlamp_j1 : (∑ s : Fin 3, lamp s * (C s j₁ : ℚ)) = 0 := by
                have hc1 : ∀ s : Fin 3, (C s j₁ : ℚ) = (uPlus s : ℚ) + (uMinus s : ℚ) := by
                  intro s
                  have hZ : C s j₁ = uPlus s + uMinus s := by
                    have := huPlus_mul s; have := huMinus_mul s; omega
                  exact_mod_cast hZ
                simp_rw [hc1, mul_add, Finset.sum_add_distrib, hlamp_up, hlamp_um, add_zero]
              have hlamp_j2 : (∑ s : Fin 3, lamp s * (C s j₂ : ℚ)) = 0 := by
                have hc2 : ∀ s : Fin 3, (C s j₂ : ℚ) = (uPlus s : ℚ) - (uMinus s : ℚ) := by
                  intro s
                  have hZ : C s j₂ = uPlus s - uMinus s := by
                    have := huPlus_mul s; have := huMinus_mul s; omega
                  exact_mod_cast hZ
                simp_rw [hc2, mul_sub, Finset.sum_sub_distrib, hlamp_up, hlamp_um, sub_self]
              apply hnot_unit (ι ip)
              refine ⟨lamp, fun l ↦ ?_⟩
              by_cases hl1 : l = j₁
              · subst hl1
                have hne : l ≠ ι ip := (Fin.succAbove_ne l _).symm
                simp [hne, hlamp_j1]
              · rcases Fin.exists_succAbove_eq hl1 with ⟨k, rfl⟩
                by_cases hk2 : k = j₂'
                · subst hk2
                  have hne : j₁.succAbove k ≠ ι ip := fun h ↦
                    (Fin.succAbove_ne k ip) ((Fin.succAbove_right_injective (p := j₁)) h).symm
                  simp only [hne, ↓reduceIte]; rw [hj₂'_eq, hlamp_j2]
                · rcases Fin.exists_succAbove_eq hk2 with ⟨i, rfl⟩
                  change (∑ s : Fin 3, lamp s * (C s (ι i) : ℚ)) = if ι i = ι ip then 1 else 0
                  rw [hlamp_rest i]; simp [hinj_ι.eq_iff]
            · -- `ip ≠ im`: permute `(j₂, j₁, ι ip, ι im, ι iq)` to `(0, 1, 2, 3, 4)` and identify
              -- `charSubtorus (fun s i ↦ C s (σ i))` with `fiveFormSubtorus α β cu cw`!
              have hex_iq : ∃ iq : Fin 3, iq ≠ ip ∧ iq ≠ im := by
                fin_cases ip <;> fin_cases im <;> first | exact False.elim (hipm rfl) | decide
              rcases hex_iq with ⟨iq, hiq_p, hiq_m⟩
              have hι_ne1 : ∀ i : Fin 3, ι i ≠ j₁ := fun i ↦ Fin.succAbove_ne j₁ _
              have hι_ne2 : ∀ i : Fin 3, ι i ≠ j₂ := by
                intro i heq
                rw [← hj₂'_eq] at heq
                exact Fin.succAbove_ne j₂' i ((Fin.succAbove_right_injective (p := j₁)) heq)
              let f : Fin 5 → Fin 5 := ![j₂, j₁, ι ip, ι im, ι iq]
              have hf_inj : Function.Injective f := by
                intro a b hab
                fin_cases a <;> fin_cases b <;> dsimp [f] at hab ⊢
                all_goals exfalso
                · exact hj₁₂.symm hab
                · exact hι_ne2 ip hab.symm
                · exact hι_ne2 im hab.symm
                · exact hι_ne2 iq hab.symm
                · exact hj₁₂ hab
                · exact hι_ne1 ip hab.symm
                · exact hι_ne1 im hab.symm
                · exact hι_ne1 iq hab.symm
                · exact hι_ne2 ip hab
                · exact hι_ne1 ip hab
                · exact hipm (hinj_ι hab)
                · exact hiq_p (hinj_ι hab).symm
                · exact hι_ne2 im hab
                · exact hι_ne1 im hab
                · exact hipm (hinj_ι hab.symm)
                · exact hiq_m (hinj_ι hab).symm
                · exact hι_ne2 iq hab
                · exact hι_ne1 iq hab
                · exact hiq_p (hinj_ι hab)
                · exact hiq_m (hinj_ι hab)
              have hf_bij : Function.Bijective f :=
                (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩
              let σ : Fin 5 ≃ Fin 5 := Equiv.ofBijective f hf_bij
              have hσ0 : σ 0 = j₂ := rfl
              have hσ1 : σ 1 = j₁ := rfl
              have hσ2 : σ 2 = ι ip := rfl
              have hσ3 : σ 3 = ι im := rfl
              have hσ4 : σ 4 = ι iq := rfl
              let Cσ : Fin 3 → Fin 5 → ℤ := fun s i ↦ C s (σ i)
              have hsurj_σ : Function.Surjective (intMatVec Cσ) := by
                intro m
                rcases hsurj m with ⟨z, hz⟩
                refine ⟨fun i ↦ z (σ i), ?_⟩
                ext s
                have hsum : (∑ i : Fin 5, C s (σ i) * z (σ i)) = ∑ j : Fin 5, C s j * z j :=
                  Fintype.sum_equiv σ _ _ fun _ ↦ rfl
                change (∑ i : Fin 5, C s (σ i) * z (σ i)) = m s
                rw [hsum]; exact congrArg (fun g ↦ g s) hz
              -- Construct `(α, β, cu, cw)` from `(lamp, lamm, lamq)`:
              let α : ℚ := ∑ s : Fin 3, lamp s * (Cσ s 0 : ℚ)
              let β : ℚ := -(∑ s : Fin 3, lamm s * (Cσ s 0 : ℚ))
              have hlamp_sum01 :
                  (∑ s : Fin 3, lamp s * (Cσ s 1 : ℚ)) + (∑ s : Fin 3, lamp s * (Cσ s 0 : ℚ)) = 0 := by
                have h2u : ∀ s : Fin 3, (Cσ s 1 : ℚ) + (Cσ s 0 : ℚ) = 2 * (uPlus s : ℚ) := by
                  intro s; dsimp [Cσ]; rw [hσ1, hσ0]; exact_mod_cast (huPlus_mul s).symm
                calc
                  (∑ s : Fin 3, lamp s * (Cσ s 1 : ℚ)) + (∑ s : Fin 3, lamp s * (Cσ s 0 : ℚ))
                    = ∑ s : Fin 3, lamp s * ((Cσ s 1 : ℚ) + (Cσ s 0 : ℚ)) := by
                      rw [← Finset.sum_add_distrib]
                      refine Finset.sum_congr rfl fun s _ ↦ by ring
                  _ = 2 * ∑ s : Fin 3, lamp s * (uPlus s : ℚ) := by
                      simp_rw [h2u]; rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun s _ ↦ by ring
                  _ = 0 := by rw [hlamp_up, mul_zero]
              have hlamm_diff01 :
                  (∑ s : Fin 3, lamm s * (Cσ s 1 : ℚ)) - (∑ s : Fin 3, lamm s * (Cσ s 0 : ℚ)) = 0 := by
                have h2u : ∀ s : Fin 3, (Cσ s 1 : ℚ) - (Cσ s 0 : ℚ) = 2 * (uMinus s : ℚ) := by
                  intro s; dsimp [Cσ]; rw [hσ1, hσ0]; exact_mod_cast (huMinus_mul s).symm
                calc
                  (∑ s : Fin 3, lamm s * (Cσ s 1 : ℚ)) - (∑ s : Fin 3, lamm s * (Cσ s 0 : ℚ))
                    = ∑ s : Fin 3, lamm s * ((Cσ s 1 : ℚ) - (Cσ s 0 : ℚ)) := by
                      rw [← Finset.sum_sub_distrib]
                      refine Finset.sum_congr rfl fun s _ ↦ by ring
                  _ = 2 * ∑ s : Fin 3, lamm s * (uMinus s : ℚ) := by
                      simp_rw [h2u]; rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun s _ ↦ by ring
                  _ = 0 := by rw [hlamm_um, mul_zero]
              have hlamp_vals :
                  (∑ s : Fin 3, lamp s * (Cσ s 0 : ℚ)) = α ∧
                  (∑ s : Fin 3, lamp s * (Cσ s 1 : ℚ)) = -α ∧
                  (∑ s : Fin 3, lamp s * (Cσ s 2 : ℚ)) = 1 ∧
                  (∑ s : Fin 3, lamp s * (Cσ s 3 : ℚ)) = 0 ∧
                  (∑ s : Fin 3, lamp s * (Cσ s 4 : ℚ)) = 0 := by
                refine ⟨rfl, by dsimp [α] at *; linarith, ?_, ?_, ?_⟩
                · simpa [Cσ, hσ2] using hlamp_rest ip
                · simpa [Cσ, hσ3, Ne.symm hipm] using hlamp_rest im
                · simpa [Cσ, hσ4, hiq_p] using hlamp_rest iq
              have hlamm_vals :
                  (∑ s : Fin 3, lamm s * (Cσ s 0 : ℚ)) = -β ∧
                  (∑ s : Fin 3, lamm s * (Cσ s 1 : ℚ)) = -β ∧
                  (∑ s : Fin 3, lamm s * (Cσ s 2 : ℚ)) = 0 ∧
                  (∑ s : Fin 3, lamm s * (Cσ s 3 : ℚ)) = 1 ∧
                  (∑ s : Fin 3, lamm s * (Cσ s 4 : ℚ)) = 0 := by
                refine ⟨by dsimp [β]; ring, by dsimp [β] at *; linarith, ?_, ?_, ?_⟩
                · simpa [Cσ, hσ2, hipm] using hlamm_rest ip
                · simpa [Cσ, hσ3] using hlamm_rest im
                · simpa [Cσ, hσ4, hiq_m] using hlamm_rest iq
              have hσ_ite : ∀ (l k : Fin 5),
                  (if l = σ k then (1 : ℚ) else 0) = if σ.symm l = k then 1 else 0 := by
                intro l k
                by_cases h : l = σ k
                · subst h; simp
                · have hne : σ.symm l ≠ k := fun h' ↦ h (by rw [← h', σ.apply_symm_apply])
                  simp [h, hne]
              have hα_nz : α ≠ 0 := by
                intro hα0
                apply hnot_unit (σ 2)
                refine ⟨lamp, fun l ↦ ?_⟩
                rw [hσ_ite l 2]
                have hsum : (∑ s : Fin 3, lamp s * (C s l : ℚ)) =
                    ∑ s : Fin 3, lamp s * (Cσ s (σ.symm l) : ℚ) := by
                  dsimp [Cσ]; rw [σ.apply_symm_apply]
                rw [hsum]
                generalize σ.symm l = idx
                fin_cases idx
                · simpa [hα0] using hlamp_vals.1
                · simpa [hα0] using hlamp_vals.2.1
                · exact hlamp_vals.2.2.1
                · exact hlamp_vals.2.2.2.1
                · exact hlamp_vals.2.2.2.2
              have hβ_nz : β ≠ 0 := by
                intro hβ0
                apply hnot_unit (σ 3)
                refine ⟨lamm, fun l ↦ ?_⟩
                rw [hσ_ite l 3]
                have hsum : (∑ s : Fin 3, lamm s * (C s l : ℚ)) =
                    ∑ s : Fin 3, lamm s * (Cσ s (σ.symm l) : ℚ) := by
                  dsimp [Cσ]; rw [σ.apply_symm_apply]
                rw [hsum]
                generalize σ.symm l = idx
                fin_cases idx
                · simpa [hβ0] using hlamm_vals.1
                · simpa [hβ0] using hlamm_vals.2.1
                · exact hlamm_vals.2.2.1
                · exact hlamm_vals.2.2.2.1
                · exact hlamm_vals.2.2.2.2
              -- Pick `s₀ : Fin 3` with `Cσ s₀ 4 ≠ 0` and build `lamq`:
              have hex_s₀ : ∃ s₀ : Fin 3, Cσ s₀ 4 ≠ 0 := by
                by_contra hall
                apply hnz_col (σ 4)
                ext s
                by_contra hs
                exact hall ⟨s, hs⟩
              rcases hex_s₀ with ⟨s₀, hs₀_nz⟩
              let c₀ : ℚ := (Cσ s₀ 4 : ℚ)
              have hc₀_nz : c₀ ≠ 0 := by dsimp [c₀]; exact_mod_cast hs₀_nz
              let lamq : Fin 3 → ℚ := fun s ↦
                ((if s = s₀ then (1 : ℚ) else 0) -
                  (Cσ s₀ 2 : ℚ) * lamp s - (Cσ s₀ 3 : ℚ) * lamm s) / (-c₀)
              have hlamq_eval : ∀ i : Fin 5,
                  (∑ s : Fin 3, lamq s * (Cσ s i : ℚ)) =
                    ((Cσ s₀ i : ℚ) - (Cσ s₀ 2 : ℚ) * (∑ s : Fin 3, lamp s * (Cσ s i : ℚ)) -
                      (Cσ s₀ 3 : ℚ) * (∑ s : Fin 3, lamm s * (Cσ s i : ℚ))) / (-c₀) := by
                intro i
                dsimp [lamq]
                simp_rw [div_mul_eq_mul_div]
                rw [← Finset.sum_div]
                congr 1
                have h1 : (∑ s : Fin 3, (if s = s₀ then (1 : ℚ) else 0) * (Cσ s i : ℚ)) =
                    (Cσ s₀ i : ℚ) := by simp
                rw [← h1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
                  ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun s _ ↦ by ring
              have hlamq_2 : (∑ s : Fin 3, lamq s * (Cσ s 2 : ℚ)) = 0 := by
                rw [hlamq_eval 2, hlamp_vals.2.2.1, hlamm_vals.2.2.1]; ring
              have hlamq_3 : (∑ s : Fin 3, lamq s * (Cσ s 3 : ℚ)) = 0 := by
                rw [hlamq_eval 3, hlamp_vals.2.2.2.1, hlamm_vals.2.2.2.1]; ring
              have hlamq_4 : (∑ s : Fin 3, lamq s * (Cσ s 4 : ℚ)) = -1 := by
                rw [hlamq_eval 4, hlamp_vals.2.2.2.2, hlamm_vals.2.2.2.2]
                dsimp [c₀]; field_simp [hc₀_nz]; ring
              let d₀ : ℚ := ∑ s : Fin 3, lamq s * (Cσ s 0 : ℚ)
              let d₁ : ℚ := ∑ s : Fin 3, lamq s * (Cσ s 1 : ℚ)
              let cu : ℚ := (d₁ - d₀) / 2
              let cw : ℚ := (d₁ + d₀) / 2
              have hcuw_nz : cu ≠ 0 ∨ cw ≠ 0 := by
                by_contra hboth
                have hcu0 : cu = 0 := by_contra fun h ↦ hboth (Or.inl h)
                have hcw0 : cw = 0 := by_contra fun h ↦ hboth (Or.inr h)
                have hd₀0 : d₀ = 0 := by dsimp [cu, cw] at hcu0 hcw0; linarith
                have hd₁0 : d₁ = 0 := by dsimp [cu, cw] at hcu0 hcw0; linarith
                apply hnot_unit (σ 4)
                refine ⟨fun s ↦ -lamq s, fun l ↦ ?_⟩
                rw [hσ_ite l 4]
                have hneg_sum : (∑ s : Fin 3, (-lamq s) * (C s l : ℚ)) =
                    -(∑ s : Fin 3, lamq s * (Cσ s (σ.symm l) : ℚ)) := by
                  dsimp [Cσ]; rw [σ.apply_symm_apply, ← Finset.sum_neg_distrib]
                  refine Finset.sum_congr rfl fun s _ ↦ by ring
                rw [hneg_sum]
                generalize σ.symm l = idx
                fin_cases idx
                · change -d₀ = _; simp [hd₀0]
                · change -d₁ = _; simp [hd₁0]
                · simp [hlamq_2]
                · simp [hlamq_3]
                · simp [hlamq_4]
              -- `3 × 3` matrix inverse identity `(N' * M) = 1` over `ℚ`:
              let M : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of fun r s ↦ ![lamp, lamm, lamq] r s
              let N' : Matrix (Fin 3) (Fin 3) ℚ :=
                Matrix.of fun s r ↦ (![(1 : ℚ), 1, -1] r) * (Cσ s (![(2 : Fin 5), 3, 4] r) : ℚ)
              have hMN' : M * N' = 1 := by
                ext r₁ r₂
                simp only [Matrix.mul_apply, M, N', Matrix.of_apply, Matrix.one_apply]
                have hpull : (∑ s : Fin 3, (![lamp, lamm, lamq] r₁ s) *
                    ((![(1 : ℚ), 1, -1] r₂) * (Cσ s (![(2 : Fin 5), 3, 4] r₂) : ℚ))) =
                    (![(1 : ℚ), 1, -1] r₂) *
                      ∑ s : Fin 3, (![lamp, lamm, lamq] r₁ s) * (Cσ s (![(2 : Fin 5), 3, 4] r₂) : ℚ) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun s _ ↦ by ring
                rw [hpull]
                fin_cases r₁ <;> fin_cases r₂ <;>
                  simp [hlamp_vals.2.2.1, hlamp_vals.2.2.2.1, hlamp_vals.2.2.2.2,
                    hlamm_vals.2.2.1, hlamm_vals.2.2.2.1, hlamm_vals.2.2.2.2,
                    hlamq_2, hlamq_3, hlamq_4]
              have hN'M : N' * M = 1 := mul_eq_one_comm.mp hMN'
              have hrow_decomp : ∀ (s : Fin 3) (i : Fin 5),
                  (Cσ s i : ℝ) =
                    (Cσ s 2 : ℝ) * ((∑ t : Fin 3, lamp t * (Cσ t i : ℚ)) : ℝ) +
                    (Cσ s 3 : ℝ) * ((∑ t : Fin 3, lamm t * (Cσ t i : ℚ)) : ℝ) -
                    (Cσ s 4 : ℝ) * ((∑ t : Fin 3, lamq t * (Cσ t i : ℚ)) : ℝ) := by
                intro s i
                have hQ : (Cσ s i : ℚ) =
                    (Cσ s 2 : ℚ) * (∑ t : Fin 3, lamp t * (Cσ t i : ℚ)) +
                    (Cσ s 3 : ℚ) * (∑ t : Fin 3, lamm t * (Cσ t i : ℚ)) -
                    (Cσ s 4 : ℚ) * (∑ t : Fin 3, lamq t * (Cσ t i : ℚ)) := by
                  have hdelta : ∀ t : Fin 3,
                      (Cσ s 2 : ℚ) * lamp t + (Cσ s 3 : ℚ) * lamm t - (Cσ s 4 : ℚ) * lamq t =
                        if s = t then 1 else 0 := by
                    intro t
                    have hentry : (N' * M) s t = (1 : Matrix (Fin 3) (Fin 3) ℚ) s t :=
                      congrArg (fun A ↦ A s t) hN'M
                    have hsum3 : (N' * M) s t =
                        N' s 0 * M 0 t + N' s 1 * M 1 t + N' s 2 * M 2 t := by
                      simp [Matrix.mul_apply, Fin.sum_univ_three]
                    rw [hsum3] at hentry
                    have h0 : N' s 0 * M 0 t = (Cσ s 2 : ℚ) * lamp t := by dsimp [N', M]; ring
                    have h1 : N' s 1 * M 1 t = (Cσ s 3 : ℚ) * lamm t := by dsimp [N', M]; ring
                    have h2 : N' s 2 * M 2 t = -((Cσ s 4 : ℚ) * lamq t) := by dsimp [N', M]; ring
                    rw [h0, h1, h2] at hentry
                    simp only [Matrix.one_apply] at hentry
                    linarith
                  have hid : (Cσ s i : ℚ) = ∑ t : Fin 3, (if s = t then (1 : ℚ) else 0) * (Cσ t i : ℚ) := by
                    simp
                  rw [hid]
                  simp_rw [← hdelta]
                  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
                    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
                  refine Finset.sum_congr rfl fun t _ ↦ by ring
                exact_mod_cast hQ
              -- Cast functional evaluations on `Cσ` directly to `ℝ`:
              let coeffR (lam : Fin 3 → ℚ) (j : Fin 5) : ℝ :=
                ∑ s : Fin 3, (lam s : ℝ) * (Cσ s j : ℝ)
              have hcoeff_p : coeffR lamp 0 = (α : ℝ) ∧ coeffR lamp 1 = -(α : ℝ) ∧
                  coeffR lamp 2 = 1 ∧ coeffR lamp 3 = 0 ∧ coeffR lamp 4 = 0 :=
                ⟨by dsimp [coeffR]; exact_mod_cast hlamp_vals.1,
                 by dsimp [coeffR]; exact_mod_cast hlamp_vals.2.1,
                 by dsimp [coeffR]; exact_mod_cast hlamp_vals.2.2.1,
                 by dsimp [coeffR]; exact_mod_cast hlamp_vals.2.2.2.1,
                 by dsimp [coeffR]; exact_mod_cast hlamp_vals.2.2.2.2⟩
              have hcoeff_m : coeffR lamm 0 = -(β : ℝ) ∧ coeffR lamm 1 = -(β : ℝ) ∧
                  coeffR lamm 2 = 0 ∧ coeffR lamm 3 = 1 ∧ coeffR lamm 4 = 0 :=
                ⟨by dsimp [coeffR]; exact_mod_cast hlamm_vals.1,
                 by dsimp [coeffR]; exact_mod_cast hlamm_vals.2.1,
                 by dsimp [coeffR]; exact_mod_cast hlamm_vals.2.2.1,
                 by dsimp [coeffR]; exact_mod_cast hlamm_vals.2.2.2.1,
                 by dsimp [coeffR]; exact_mod_cast hlamm_vals.2.2.2.2⟩
              have hcoeff_q : coeffR lamq 0 = (cw : ℝ) - (cu : ℝ) ∧
                  coeffR lamq 1 = (cw : ℝ) + (cu : ℝ) ∧
                  coeffR lamq 2 = 0 ∧ coeffR lamq 3 = 0 ∧ coeffR lamq 4 = -1 :=
                ⟨by
                  have : d₀ = cw - cu := by dsimp [cu, cw]; ring
                  dsimp [coeffR]; exact_mod_cast this,
                 by
                  have : d₁ = cw + cu := by dsimp [cu, cw]; ring
                  dsimp [coeffR]; exact_mod_cast this,
                 by dsimp [coeffR]; exact_mod_cast hlamq_2,
                 by dsimp [coeffR]; exact_mod_cast hlamq_3,
                 by dsimp [coeffR]; exact_mod_cast hlamq_4⟩
              -- Identify `charSubtorus Cσ = fiveFormSubtorus α β cu cw`:
              have hsub_eq : charSubtorus Cσ = fiveFormSubtorus α β cu cw := by
                rw [charSubtorus_eq_ker_add_int_of_surjective hsurj_σ]
                ext x
                simp only [Set.mem_ofPred, fiveFormSubtorus]
                constructor
                · rintro ⟨v, z, hv, hxz⟩
                  refine ⟨v 1 - v 0, v 1 + v 0, z, fun i ↦ ?_⟩
                  rw [hxz i]
                  congr 1
                  have hdot_lam : ∀ lam : Fin 3 → ℚ, (∑ j : Fin 5, coeffR lam j * v j) = 0 := by
                    intro lam
                    have hswap : (∑ j : Fin 5, coeffR lam j * v j) =
                        ∑ s : Fin 3, (lam s : ℝ) * (∑ j : Fin 5, (Cσ s j : ℝ) * v j) := by
                      dsimp [coeffR]
                      simp_rw [Finset.sum_mul, Finset.mul_sum]
                      rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl fun s _ ↦
                        Finset.sum_congr rfl fun j _ ↦ by ring
                    rw [hswap]; simp [hv]
                  have hp := hdot_lam lamp
                  have hm := hdot_lam lamm
                  have hq := hdot_lam lamq
                  rw [Fin.sum_univ_five, hcoeff_p.1, hcoeff_p.2.1, hcoeff_p.2.2.1,
                    hcoeff_p.2.2.2.1, hcoeff_p.2.2.2.2] at hp
                  rw [Fin.sum_univ_five, hcoeff_m.1, hcoeff_m.2.1, hcoeff_m.2.2.1,
                    hcoeff_m.2.2.2.1, hcoeff_m.2.2.2.2] at hm
                  rw [Fin.sum_univ_five, hcoeff_q.1, hcoeff_q.2.1, hcoeff_q.2.2.1,
                    hcoeff_q.2.2.2.1, hcoeff_q.2.2.2.2] at hq
                  have hv2 : v 2 = (α : ℝ) * (v 1 - v 0) := by linear_combination hp
                  have hv3 : v 3 = (β : ℝ) * (v 1 + v 0) := by linear_combination hm
                  have hv4 : v 4 = (cu : ℝ) * (v 1 - v 0) + (cw : ℝ) * (v 1 + v 0) := by
                    linear_combination -hq
                  fin_cases i
                  · dsimp [fiveFormVec]; ring
                  · dsimp [fiveFormVec]; ring
                  · dsimp [fiveFormVec]; rw [hv2]
                  · dsimp [fiveFormVec]; rw [hv3]
                  · dsimp [fiveFormVec]; rw [hv4]
                · rintro ⟨u, w, z, hxz⟩
                  refine ⟨fiveFormVec α β cu cw u w, z, fun s ↦ ?_, hxz⟩
                  have hrow' : ∀ j : Fin 5, (Cσ s j : ℝ) =
                      (Cσ s 2 : ℝ) * coeffR lamp j +
                      (Cσ s 3 : ℝ) * coeffR lamm j -
                      (Cσ s 4 : ℝ) * coeffR lamq j := by
                    intro j
                    have hr := hrow_decomp s j
                    dsimp [coeffR]
                    push_cast at hr
                    exact hr
                  have hsum_rw : (∑ j : Fin 5, (Cσ s j : ℝ) * fiveFormVec α β cu cw u w j) =
                      ∑ j : Fin 5,
                        ((Cσ s 2 : ℝ) * coeffR lamp j +
                          (Cσ s 3 : ℝ) * coeffR lamm j -
                          (Cσ s 4 : ℝ) * coeffR lamq j) *
                        fiveFormVec α β cu cw u w j :=
                    Finset.sum_congr rfl fun j _ ↦ by rw [hrow' j]
                  have hexp : (∑ j : Fin 5,
                      ((Cσ s 2 : ℝ) * coeffR lamp j +
                        (Cσ s 3 : ℝ) * coeffR lamm j -
                        (Cσ s 4 : ℝ) * coeffR lamq j) *
                      fiveFormVec α β cu cw u w j) =
                      (Cσ s 2 : ℝ) * (∑ j : Fin 5, coeffR lamp j * fiveFormVec α β cu cw u w j) +
                      (Cσ s 3 : ℝ) * (∑ j : Fin 5, coeffR lamm j * fiveFormVec α β cu cw u w j) -
                      (Cσ s 4 : ℝ) * (∑ j : Fin 5, coeffR lamq j * fiveFormVec α β cu cw u w j) := by
                    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
                      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
                    refine Finset.sum_congr rfl fun j _ ↦ by ring
                  rw [hsum_rw, hexp]
                  have hp0 : (∑ j : Fin 5, coeffR lamp j * fiveFormVec α β cu cw u w j) = 0 := by
                    rw [Fin.sum_univ_five, hcoeff_p.1, hcoeff_p.2.1, hcoeff_p.2.2.1,
                      hcoeff_p.2.2.2.1, hcoeff_p.2.2.2.2]
                    dsimp [fiveFormVec]; ring
                  have hm0 : (∑ j : Fin 5, coeffR lamm j * fiveFormVec α β cu cw u w j) = 0 := by
                    rw [Fin.sum_univ_five, hcoeff_m.1, hcoeff_m.2.1, hcoeff_m.2.2.1,
                      hcoeff_m.2.2.2.1, hcoeff_m.2.2.2.2]
                    dsimp [fiveFormVec]; ring
                  have hq0 : (∑ j : Fin 5, coeffR lamq j * fiveFormVec α β cu cw u w j) = 0 := by
                    rw [Fin.sum_univ_five, hcoeff_q.1, hcoeff_q.2.1, hcoeff_q.2.2.1,
                      hcoeff_q.2.2.2.1, hcoeff_q.2.2.2.2]
                    dsimp [fiveFormVec]; ring
                  rw [hp0, hm0, hq0]; ring
              -- Apply `fiveFormDichotomy_all` to `(α, β, cu, cw)`!
              rcases fiveFormDichotomy_all hα_nz hβ_nz hcuw_nz with ⟨u, w, huw⟩ | ⟨a, b, hab, hperm⟩
              · left
                let y : Fin 5 → ℝ := fiveFormVec α β cu cw u w
                have hy_mem : y ∈ charSubtorus Cσ := by
                  rw [hsub_eq]
                  exact ⟨u, w, 0, fun i ↦ by simp [y]⟩
                let x : Fin 5 → ℝ := fun j ↦ y (σ.symm j)
                refine ⟨x, ?_, fun j ↦ huw (σ.symm j)⟩
                intro s
                rcases hy_mem s with ⟨z, hz⟩
                refine ⟨z, ?_⟩
                have hsum : (∑ j : Fin 5, (C s j : ℝ) * x j) =
                    ∑ i : Fin 5, (Cσ s i : ℝ) * y i := by
                  symm
                  refine Fintype.sum_equiv σ _ _ fun i ↦ ?_
                  dsimp [Cσ, x]; rw [σ.symm_apply_apply]
                rw [hsum, hz]
              · right
                have hpermC : IsSignedCoordPerm (charSubtorus C) (fiveFormSubtorus α β cu cw) := by
                  rw [← hsub_eq]
                  exact isSignedCoordPerm_charSubtorus_perm C σ
                exact ⟨a, b, hab, isSignedCoordPerm_trans hpermC hperm⟩
      · -- Case 2: All 5 columns of `C` modulo `2` are pairwise distinct and nonzero in `(ZMod 2)^3 \ {0}`:
        left
        have hinj5 : Function.Injective (fun j : Fin 5 ↦ fun s : Fin 3 ↦ (C s j : ZMod 2)) := by
          intro j₁ j₂ heq
          by_contra hne
          exact hcase1 ⟨j₁, j₂, hne, heq⟩
        rcases exists_zmod4_kernel_of_five_distinct_mod2 C hcol2_nz hinj5 with ⟨w4, hw4_nz, hw4_ker⟩
        let x : Fin 5 → ℝ := fun j ↦ ((w4 j).val : ℝ) / 4
        refine ⟨x, ?_, ?_⟩
        · intro s
          have hdiv4 : (4 : ℤ) ∣ ∑ j : Fin 5, C s j * ((w4 j).val : ℤ) := by
            refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp ?_
            push_cast
            have hval : ∀ j : Fin 5, (((w4 j).val : ℕ) : ZMod 4) = w4 j :=
              fun j ↦ ZMod.natCast_zmod_val (w4 j)
            simp_rw [hval]
            exact hw4_ker s
          rcases hdiv4 with ⟨z, hz⟩
          refine ⟨z, ?_⟩
          dsimp [x]
          have hR : (∑ j : Fin 5, (C s j : ℝ) * ((w4 j).val : ℝ)) = 4 * (z : ℝ) := by
            exact_mod_cast hz
          calc
            ∑ j : Fin 5, (C s j : ℝ) * (((w4 j).val : ℝ) / 4)
              = (∑ j : Fin 5, (C s j : ℝ) * ((w4 j).val : ℝ)) / 4 := by
                rw [Finset.sum_div]
                refine Finset.sum_congr rfl fun j _ ↦ by ring
            _ = (z : ℝ) := by rw [hR]; ring
        · intro j
          have hlt4 : (w4 j).val < 4 := (w4 j).val_lt
          have hpos4 : 1 ≤ (w4 j).val := by
            by_contra h0
            have hv0 : (w4 j).val = 0 := by omega
            have hw0 : w4 j = 0 := by
              rw [← ZMod.natCast_zmod_val (w4 j), hv0]; simp
            exact hw4_nz j hw0
          have hx1 : 1 / 4 ≤ x j := by
            dsimp [x]
            have : (1 : ℝ) ≤ ((w4 j).val : ℝ) := by exact_mod_cast hpos4
            linarith
          have hx2 : x j ≤ 3 / 4 := by
            dsimp [x]
            have hle3 : (w4 j).val ≤ 3 := by omega
            have : ((w4 j).val : ℝ) ≤ (3 : ℝ) := by exact_mod_cast hle3
            linarith
          exact quarter_le_distInt_of_mem_Icc hx1 hx2

/-! ### Section 3: Main Classification on `𝕋^5` and Full `n ≥ 4` Top-Band Stabilization -/

/-- Subtorus-level wrapper for `fiveFormDichotomy_all`: every rational five-form subtorus
(`α ≠ 0`, `β ≠ 0`, `(cu, cw) ≠ (0, 0)`) either contains a point with all five torus distances
`≥ 1 / 4` or is a signed coordinate permutation of `b2ExtSubtorus a b` (`(a, b) ≠ (0, 0)`). -/
theorem fiveForm_loneliness_ge_quarter_or_b2Ext {α β cu cw : ℚ}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hnz : cu ≠ 0 ∨ cw ≠ 0) :
    (∃ x ∈ fiveFormSubtorus α β cu cw, ∀ i : Fin 5, 1 / 4 ≤ distInt (x i)) ∨
    (∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧
      IsSignedCoordPerm (fiveFormSubtorus α β cu cw) (b2ExtSubtorus a b)) := by
  rcases fiveFormDichotomy_all hα hβ hnz with ⟨u, w, huw⟩ | hperm
  · exact Or.inl ⟨fiveFormVec α β cu cw u w, ⟨u, w, 0, fun i ↦ by simp⟩, huw⟩
  · exact Or.inr hperm

/-- **Theorem (Complete Classification & Exact Closed-Form Formula for `2`-Dimensional Subtori of
`𝕋^5` Below `1 / 4`, Settling the Subtorus Formulation of Bonfioli's Conjecture 6 at `n = 5`)**:
every proper `2`-dimensional subtorus `U ⊆ (ℝ/ℤ)^5` without a free coordinate that satisfies
`subtorusMaxLoneliness U < 1 / 4` (equivalently `1 / 4 < subtorusCenterDist U`) is a signed
coordinate permutation of `b2ExtSubtorus a b` for some `(a, b) ∈ ℤ^2 \ {(0, 0)}`, and therefore has
`subtorusMaxLoneliness U = s(a, b) / (4 s(a, b) + 1)` (`s(a, b) = b2ExtIndex a b ≥ 2`),
`subtorusCenterDist U = 1 / 2 - s(a, b) / (4 s(a, b) + 1)`, and
`subtorusCenterDist U ∈ S_1(𝕋^4)`. -/
theorem five_no_free_coord_below_quarter_eq_b2Ext
    {U : Set (Fin 5 → ℝ)} (hU : IsSubtorusOfDim 2 5 U)
    (hprop : IsProperSubtorus U) (hnofree : ¬ HasFreeCoordinate U)
    (hlt : subtorusMaxLoneliness U < 1 / 4) :
    ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧
      IsSignedCoordPerm U (b2ExtSubtorus a b) ∧
      subtorusMaxLoneliness U =
        (b2ExtIndex a b : ℝ) / (4 * (b2ExtIndex a b : ℝ) + 1) ∧
      subtorusCenterDist U =
        1 / 2 - (b2ExtIndex a b : ℝ) / (4 * (b2ExtIndex a b : ℝ) + 1) ∧
      subtorusCenterDist U ∈ lonelyRunnerSpectrum 1 4 := by
  rcases exists_surjective_charMatrix_of_isSubtorusOfDim hU with
    ⟨_, C, hsurj, hU_eq, hzero_free, hproper_not_unit⟩
  have hnz_col : ∀ j : Fin 5, (fun s : Fin 3 ↦ C s j) ≠ 0 := by
    intro j h0
    apply hnofree
    exact hzero_free ⟨j, fun s ↦ congrArg (fun f ↦ f s) h0⟩
  have hnot_unit : ∀ j : Fin 5,
      ¬ ∃ lam : Fin 3 → ℚ, ∀ l : Fin 5,
        (∑ s : Fin 3, lam s * (C s l : ℚ)) = if l = j then 1 else 0 :=
    hproper_not_unit hprop
  rcases charMatrix_five_dichotomy C hsurj hnz_col hnot_unit with
    ⟨x, hx_mem, hx_dist⟩ | ⟨a, b, hab, hperm⟩
  · exfalso
    rw [← hU_eq] at hx_mem
    have hge : 1 / 4 ≤ subtorusMaxLoneliness U :=
      (le_subtorusMaxLoneliness_iff_exists (by norm_num : 0 < 5) hU).mpr ⟨x, hx_mem, hx_dist⟩
    linarith
  · rw [← hU_eq] at hperm
    rcases subtorusMaxLoneliness_b2ExtSubtorus hab with ⟨hml_b2, hd_b2, hspec_b2⟩
    have hmlU : subtorusMaxLoneliness U = subtorusMaxLoneliness (b2ExtSubtorus a b) :=
      subtorusMaxLoneliness_of_isSignedCoordPerm hperm
    have hdU : subtorusCenterDist U = subtorusCenterDist (b2ExtSubtorus a b) :=
      subtorusCenterDist_of_isSignedCoordPerm hperm (isSubtorusOfDim_b2ExtSubtorus a b)
    exact ⟨a, b, hab, hperm, hmlU.trans hml_b2, hdU.trans hd_b2, hdU.symm ▸ hspec_b2⟩

/-- **Theorem (`n = 5 → n = 4` Top-Band Coincidence in Codimension `3`)**:
the `2`-dimensional subtorus Lonely Runner spectrum of `𝕋^5` above `1 / 4` coincides with the
`1`-dimensional (`4`-runner) Lonely Runner spectrum of `𝕋^4` above `1 / 4`:
`S_2(𝕋^5) ∩ (1 / 4, 1 / 2] = S_1(𝕋^4) ∩ (1 / 4, 1 / 2]`. -/
theorem five_subtorus_spectrum_above_quarter_eq_four :
    lonelyRunnerSpectrum 2 5 ∩ Set.Ioc (1 / 4) (1 / 2) =
      lonelyRunnerSpectrum 1 4 ∩ Set.Ioc (1 / 4) (1 / 2) := by
  apply Set.Subset.antisymm
  · rintro d ⟨⟨U, hU, hprop, rfl⟩, hd_lo, hd_hi⟩
    by_cases hfree : HasFreeCoordinate U
    · rcases drop_free_coordinate_of_hasFreeCoordinate (by norm_num : 0 < 4) hU hprop hfree with
        ⟨W, hW_dim, hW_prop, _, hW_d⟩
      exact ⟨⟨W, hW_dim, hW_prop, hW_d.symm⟩, ⟨hd_lo, hd_hi⟩⟩
    · have hlt : subtorusMaxLoneliness U < 1 / 4 := by
        have hrel := subtorusCenterDist_eq_half_sub_maxLoneliness hU
        linarith
      rcases five_no_free_coord_below_quarter_eq_b2Ext hU hprop hfree hlt with
        ⟨_, _, _, _, _, _, hmem4⟩
      exact ⟨hmem4, ⟨hd_lo, hd_hi⟩⟩
  · rintro d ⟨hd4, hd_Ioc⟩
    exact ⟨lonelyRunnerSpectrum_mono_succ 1 (by norm_num : 0 < 4) hd4, hd_Ioc⟩

/-- **Theorem (Full Unconditional `n ≥ 4` Top-Band Dimension-Stabilization in Codimension `3`,
Settling Giri & Kravitz Problem 1.6 and Trakulthongchai Conjecture 1.1 in Codimension `3` on
`(1 / 4, 1 / 2]`)**:
for every `n ≥ 4`, the codimension-`3` Lonely Runner spectrum `S_{n - 3}(𝕋^n)` on `(1 / 4, 1 / 2]`
coincides identically with the `1`-dimensional (`4`-runner) spectrum `S_1(𝕋^4) ∩ (1 / 4, 1 / 2]`:
`S_{n - 3}(𝕋^n) ∩ (1 / 4, 1 / 2] = S_1(𝕋^4) ∩ (1 / 4, 1 / 2]`. -/
theorem codim_three_spectrum_stabilizes_above_quarter_from_four (n : ℕ) (hn4 : 4 ≤ n) :
    lonelyRunnerSpectrum (n - 3) n ∩ Set.Ioc (1 / 4) (1 / 2) =
      lonelyRunnerSpectrum 1 4 ∩ Set.Ioc (1 / 4) (1 / 2) := by
  by_cases hn5 : 5 ≤ n
  · exact (codim_three_spectrum_stabilizes_above_quarter n hn5).trans
      five_subtorus_spectrum_above_quarter_eq_four
  · have hn_eq : n = 4 := by omega
    subst hn_eq
    rfl

end TruthMines.LonelyRunnerCodimensionThree
