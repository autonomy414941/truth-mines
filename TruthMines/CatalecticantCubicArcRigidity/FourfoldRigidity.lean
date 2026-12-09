import TruthMines.CatalecticantCubicArcRigidity.SimplexFrameReduction

set_option autoImplicit false

/-!
# Complete Biconditional Catalecticant Cubic Hasse-Jet Rigidity in `PG(4, F)`

Over every field `F` with `(2 : F) ≠ 0` (uniformly across characteristic `3`, characteristics
`≥ 5`, and characteristic `0`), every projective `m`-arc (`m ≥ 7`) in `PG(4, F)` (`r = 4`)
satisfies `Module.finrank F (CubicHasseJetNullspace v) ≤ 1`
(`cubicHasseJet_fourfold_finrank_le_one`), matching the unique secant-variety cubic `σ₂(C₄)` of
the rational normal quartic through `r + 3 = 7` points in general linear position (cf. the
defective `(r = 4, d = 3, m = 7)` case of Alexander–Hirschowitz 1995 / Brambilla–Ottaviani 2008).

For `m ≥ 8` (`m = r + 4 = 2r`, the minimum non-trivial arc size in `PG(4, F)` and three points
below Castelnuovo's classical `2r + 3 = 11` quadric-intersection threshold):
`Module.finrank F (CubicHasseJetNullspace v) = 1 ↔ LiesOnProjectiveNRC v`
(`cubicHasseJet_fourfold_finrank_eq_one_iff`, `cubicHasseJet_fourfold_nrc_rigidity_iff`).
-/

namespace TruthMines.CatalecticantCubicArcRigidity

open MvPolynomial
open scoped Matrix

noncomputable def squarefreeCubicFive {F : Type*} [CommRing F]
    (m01 m02 m03 m04 m12 m13 m14 m23 m24 m34 : F) : MvPolynomial (Fin 5) F :=
  C m01 * X 2 * X 3 * X 4 + C m02 * X 1 * X 3 * X 4 +
  C m03 * X 1 * X 2 * X 4 + C m04 * X 1 * X 2 * X 3 +
  C m12 * X 0 * X 3 * X 4 + C m13 * X 0 * X 2 * X 4 +
  C m14 * X 0 * X 2 * X 3 + C m23 * X 0 * X 1 * X 4 +
  C m24 * X 0 * X 1 * X 3 + C m34 * X 0 * X 1 * X 2

lemma squarefreeCubicFive_isHomogeneous {F : Type*} [CommRing F]
    (m01 m02 m03 m04 m12 m13 m14 m23 m24 m34 : F) :
    (squarefreeCubicFive m01 m02 m03 m04 m12 m13 m14 m23 m24 m34).IsHomogeneous 3 := by
  have hterm : ∀ (a : F) (i j l : Fin 5), (C a * X i * X j * X l).IsHomogeneous 3 := by
    intro a i j l
    have h1 : (C a * X i).IsHomogeneous 1 := by
      simpa using (isHomogeneous_C (Fin 5) a).mul (isHomogeneous_X F i)
    have h2 : (C a * X i * X j).IsHomogeneous 2 := h1.mul (isHomogeneous_X F j)
    exact h2.mul (isHomogeneous_X F l)
  unfold squarefreeCubicFive
  rw [← mem_homogeneousSubmodule]
  repeat apply Submodule.add_mem
  all_goals { rw [mem_homogeneousSubmodule]; exact hterm _ _ _ _ }

lemma squarefreeCubicFive_decomp_of_basis_jet {F : Type*} [Field F] {m : ℕ} (hm : 5 ≤ m)
    {w : Fin m → Fin 5 → F} (hbasis : ∀ j : Fin 5, w ⟨j.1, by omega⟩ = Pi.single j 1)
    {P : MvPolynomial (Fin 5) F} (hP : P ∈ CubicHasseJetNullspace w) :
    let d01 : Fin 5 →₀ ℕ := Finsupp.single 2 1 + Finsupp.single 3 1 + Finsupp.single 4 1
    let d02 : Fin 5 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 3 1 + Finsupp.single 4 1
    let d03 : Fin 5 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 2 1 + Finsupp.single 4 1
    let d04 : Fin 5 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 2 1 + Finsupp.single 3 1
    let d12 : Fin 5 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 3 1 + Finsupp.single 4 1
    let d13 : Fin 5 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 2 1 + Finsupp.single 4 1
    let d14 : Fin 5 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 2 1 + Finsupp.single 3 1
    let d23 : Fin 5 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 4 1
    let d24 : Fin 5 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 3 1
    let d34 : Fin 5 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1
    P = squarefreeCubicFive (P.coeff d01) (P.coeff d02) (P.coeff d03) (P.coeff d04)
                     (P.coeff d12) (P.coeff d13) (P.coeff d14)
                     (P.coeff d23) (P.coeff d24) (P.coeff d34) := by
  intro d01 d02 d03 d04 d12 d13 d14 d23 d24 d34
  have hsq := squarefree_of_basis_jet hm hbasis hP
  apply MvPolynomial.ext
  intro d
  unfold squarefreeCubicFive
  simp only [coeff_add_apply, coeff_C_mul_tripleVar]
  by_cases hvalid : (∑ l : Fin 5, d l = 3) ∧ (∀ l : Fin 5, d l ≤ 1)
  · rcases hvalid with ⟨hsum, hle⟩
    have hsum5 : d 0 + d 1 + d 2 + d 3 + d 4 = 3 := by simpa [Fin.sum_univ_five] using hsum
    have h0 := hle 0; have h1 := hle 1; have h2 := hle 2; have h3 := hle 3; have h4 := hle 4
    by_cases hz0 : d 0 = 0
    · by_cases hz1 : d 1 = 0
      · have hd : d = d01 := by ext i; fin_cases i <;> simp [d01] <;> omega
        subst hd; simp [d01, Finsupp.ext_iff, Fin.forall_fin_succ]
      · by_cases hz2 : d 2 = 0
        · have hd : d = d02 := by ext i; fin_cases i <;> simp [d02] <;> omega
          subst hd; simp [d02, Finsupp.ext_iff, Fin.forall_fin_succ]
        · by_cases hz3 : d 3 = 0
          · have hd : d = d03 := by ext i; fin_cases i <;> simp [d03] <;> omega
            subst hd; simp [d03, Finsupp.ext_iff, Fin.forall_fin_succ]
          · have hd : d = d04 := by ext i; fin_cases i <;> simp [d04] <;> omega
            subst hd; simp [d04, Finsupp.ext_iff, Fin.forall_fin_succ]
    · by_cases hz1 : d 1 = 0
      · by_cases hz2 : d 2 = 0
        · have hd : d = d12 := by ext i; fin_cases i <;> simp [d12] <;> omega
          subst hd; simp [d12, Finsupp.ext_iff, Fin.forall_fin_succ]
        · by_cases hz3 : d 3 = 0
          · have hd : d = d13 := by ext i; fin_cases i <;> simp [d13] <;> omega
            subst hd; simp [d13, Finsupp.ext_iff, Fin.forall_fin_succ]
          · have hd : d = d14 := by ext i; fin_cases i <;> simp [d14] <;> omega
            subst hd; simp [d14, Finsupp.ext_iff, Fin.forall_fin_succ]
      · by_cases hz2 : d 2 = 0
        · by_cases hz3 : d 3 = 0
          · have hd : d = d23 := by ext i; fin_cases i <;> simp [d23] <;> omega
            subst hd; simp [d23, Finsupp.ext_iff, Fin.forall_fin_succ]
          · have hd : d = d24 := by ext i; fin_cases i <;> simp [d24] <;> omega
            subst hd; simp [d24, Finsupp.ext_iff, Fin.forall_fin_succ]
        · have hd : d = d34 := by ext i; fin_cases i <;> simp [d34] <;> omega
          subst hd; simp [d34, Finsupp.ext_iff, Fin.forall_fin_succ]
  · have hP0 : P.coeff d = 0 := by
      by_contra hne; exact hvalid (hsq d (mem_support_iff.mpr hne))
    rw [hP0]
    have hne : ∀ (i j l : Fin 5), i ≠ j → i ≠ l → j ≠ l →
        ¬ (Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single l 1 = d) := by
      intro i j l hij hil hjl heq
      subst heq
      apply hvalid
      refine ⟨?_, ?_⟩
      · simp [Finsupp.add_apply, Finset.sum_add_distrib]
      · intro u
        simp only [Finsupp.add_apply, Finsupp.single_apply]
        by_cases hui : i = u
        · subst hui; simp [hij.symm, hil.symm]
        · by_cases huj : j = u
          · subst huj; simp [hui, hjl.symm]
          · by_cases hul : l = u <;> simp [hui, huj, hul]
    simp [hne 2 3 4 (by decide) (by decide) (by decide), hne 1 3 4 (by decide) (by decide) (by decide),
          hne 1 2 4 (by decide) (by decide) (by decide), hne 1 2 3 (by decide) (by decide) (by decide),
          hne 0 3 4 (by decide) (by decide) (by decide), hne 0 2 4 (by decide) (by decide) (by decide),
          hne 0 2 3 (by decide) (by decide) (by decide), hne 0 1 4 (by decide) (by decide) (by decide),
          hne 0 1 3 (by decide) (by decide) (by decide), hne 0 1 2 (by decide) (by decide) (by decide)]

lemma squarefreeCubicFive_jet_iff_reciprocal {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (m01 m02 m03 m04 m12 m13 m14 m23 m24 m34 : F)
    {x : Fin 5 → F} (hx : ∀ i : Fin 5, x i ≠ 0) :
    let Q := squarefreeCubicFive m01 m02 m03 m04 m12 m13 m14 m23 m24 m34
    let y : Fin 5 → F := fun i => (x i)⁻¹
    (eval x Q = 0 ∧ ∀ j : Fin 5, eval x (pderiv j Q) = 0) ↔
    (m01 * y 1 + m02 * y 2 + m03 * y 3 + m04 * y 4 = 0 ∧
     m01 * y 0 + m12 * y 2 + m13 * y 3 + m14 * y 4 = 0 ∧
     m02 * y 0 + m12 * y 1 + m23 * y 3 + m24 * y 4 = 0 ∧
     m03 * y 0 + m13 * y 1 + m23 * y 2 + m34 * y 4 = 0 ∧
     m04 * y 0 + m14 * y 1 + m24 * y 2 + m34 * y 3 = 0) := by
  intro Q y
  have hxy : ∀ i : Fin 5, x i * y i = 1 := fun i => mul_inv_cancel₀ (hx i)
  have h0 := hxy 0; have h1 := hxy 1; have h2x := hxy 2; have h3 := hxy 3; have h4 := hxy 4
  have hQ_ev : eval x Q =
      m01 * x 2 * x 3 * x 4 + m02 * x 1 * x 3 * x 4 +
      m03 * x 1 * x 2 * x 4 + m04 * x 1 * x 2 * x 3 +
      m12 * x 0 * x 3 * x 4 + m13 * x 0 * x 2 * x 4 +
      m14 * x 0 * x 2 * x 3 + m23 * x 0 * x 1 * x 4 +
      m24 * x 0 * x 1 * x 3 + m34 * x 0 * x 1 * x 2 := by
    simp [Q, squarefreeCubicFive]
  have hd0 : eval x (pderiv 0 Q) =
      m12 * x 3 * x 4 + m13 * x 2 * x 4 + m14 * x 2 * x 3 +
      m23 * x 1 * x 4 + m24 * x 1 * x 3 + m34 * x 1 * x 2 := by
    simp only [Q, squarefreeCubicFive, map_add, map_mul, eval_C, eval_X,
               Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X]; norm_num; ring
  have hd1 : eval x (pderiv 1 Q) =
      m02 * x 3 * x 4 + m03 * x 2 * x 4 + m04 * x 2 * x 3 +
      m23 * x 0 * x 4 + m24 * x 0 * x 3 + m34 * x 0 * x 2 := by
    simp only [Q, squarefreeCubicFive, map_add, map_mul, eval_C, eval_X,
               Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X]; norm_num; ring
  have hd2 : eval x (pderiv 2 Q) =
      m01 * x 3 * x 4 + m03 * x 1 * x 4 + m04 * x 1 * x 3 +
      m13 * x 0 * x 4 + m14 * x 0 * x 3 + m34 * x 0 * x 1 := by
    simp only [Q, squarefreeCubicFive, map_add, map_mul, eval_C, eval_X,
               Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X]; norm_num; ring
  have hd3 : eval x (pderiv 3 Q) =
      m01 * x 2 * x 4 + m02 * x 1 * x 4 + m04 * x 1 * x 2 +
      m12 * x 0 * x 4 + m14 * x 0 * x 2 + m24 * x 0 * x 1 := by
    simp only [Q, squarefreeCubicFive, map_add, map_mul, eval_C, eval_X,
               Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X]; norm_num; ring
  have hd4 : eval x (pderiv 4 Q) =
      m01 * x 2 * x 3 + m02 * x 1 * x 3 + m03 * x 1 * x 2 +
      m12 * x 0 * x 3 + m13 * x 0 * x 2 + m23 * x 0 * x 1 := by
    simp only [Q, squarefreeCubicFive, map_add, map_mul, eval_C, eval_X,
               Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X]; norm_num
  constructor
  · rintro ⟨hev, hpd⟩
    have p0 := hpd 0; have p1 := hpd 1; have p2 := hpd 2; have p3 := hpd 3; have p4 := hpd 4
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · calc m01 * y 1 + m02 * y 2 + m03 * y 3 + m04 * y 4
          = m01 * y 1 * (x 2 * y 2) * (x 3 * y 3) * (x 4 * y 4) +
            m02 * (x 1 * y 1) * y 2 * (x 3 * y 3) * (x 4 * y 4) +
            m03 * (x 1 * y 1) * (x 2 * y 2) * y 3 * (x 4 * y 4) +
            m04 * (x 1 * y 1) * (x 2 * y 2) * (x 3 * y 3) * y 4 := by rw [h1, h2x, h3, h4]; ring
        _ = (eval x Q - x 0 * eval x (pderiv 0 Q)) * (y 1 * y 2 * y 3 * y 4) := by rw [hQ_ev, hd0]; ring
        _ = 0 := by rw [hev, p0]; ring
    · calc m01 * y 0 + m12 * y 2 + m13 * y 3 + m14 * y 4
          = m01 * y 0 * (x 2 * y 2) * (x 3 * y 3) * (x 4 * y 4) +
            m12 * (x 0 * y 0) * y 2 * (x 3 * y 3) * (x 4 * y 4) +
            m13 * (x 0 * y 0) * (x 2 * y 2) * y 3 * (x 4 * y 4) +
            m14 * (x 0 * y 0) * (x 2 * y 2) * (x 3 * y 3) * y 4 := by rw [h0, h2x, h3, h4]; ring
        _ = (eval x Q - x 1 * eval x (pderiv 1 Q)) * (y 0 * y 2 * y 3 * y 4) := by rw [hQ_ev, hd1]; ring
        _ = 0 := by rw [hev, p1]; ring
    · calc m02 * y 0 + m12 * y 1 + m23 * y 3 + m24 * y 4
          = m02 * y 0 * (x 1 * y 1) * (x 3 * y 3) * (x 4 * y 4) +
            m12 * (x 0 * y 0) * y 1 * (x 3 * y 3) * (x 4 * y 4) +
            m23 * (x 0 * y 0) * (x 1 * y 1) * y 3 * (x 4 * y 4) +
            m24 * (x 0 * y 0) * (x 1 * y 1) * (x 3 * y 3) * y 4 := by rw [h0, h1, h3, h4]; ring
        _ = (eval x Q - x 2 * eval x (pderiv 2 Q)) * (y 0 * y 1 * y 3 * y 4) := by rw [hQ_ev, hd2]; ring
        _ = 0 := by rw [hev, p2]; ring
    · calc m03 * y 0 + m13 * y 1 + m23 * y 2 + m34 * y 4
          = m03 * y 0 * (x 1 * y 1) * (x 2 * y 2) * (x 4 * y 4) +
            m13 * (x 0 * y 0) * y 1 * (x 2 * y 2) * (x 4 * y 4) +
            m23 * (x 0 * y 0) * (x 1 * y 1) * y 2 * (x 4 * y 4) +
            m34 * (x 0 * y 0) * (x 1 * y 1) * (x 2 * y 2) * y 4 := by rw [h0, h1, h2x, h4]; ring
        _ = (eval x Q - x 3 * eval x (pderiv 3 Q)) * (y 0 * y 1 * y 2 * y 4) := by rw [hQ_ev, hd3]; ring
        _ = 0 := by rw [hev, p3]; ring
    · calc m04 * y 0 + m14 * y 1 + m24 * y 2 + m34 * y 3
          = m04 * y 0 * (x 1 * y 1) * (x 2 * y 2) * (x 3 * y 3) +
            m14 * (x 0 * y 0) * y 1 * (x 2 * y 2) * (x 3 * y 3) +
            m24 * (x 0 * y 0) * (x 1 * y 1) * y 2 * (x 3 * y 3) +
            m34 * (x 0 * y 0) * (x 1 * y 1) * (x 2 * y 2) * y 3 := by rw [h0, h1, h2x, h3]; ring
        _ = (eval x Q - x 4 * eval x (pderiv 4 Q)) * (y 0 * y 1 * y 2 * y 3) := by rw [hQ_ev, hd4]; ring
        _ = 0 := by rw [hev, p4]; ring
  · rintro ⟨hr0, hr1, hr2, hr3, hr4⟩
    let qy := m01 * y 0 * y 1 + m02 * y 0 * y 2 + m03 * y 0 * y 3 + m04 * y 0 * y 4 +
              m12 * y 1 * y 2 + m13 * y 1 * y 3 + m14 * y 1 * y 4 + m23 * y 2 * y 3 +
              m24 * y 2 * y 4 + m34 * y 3 * y 4
    have h2qy : (2 : F) * qy = 0 := by
      calc (2 : F) * qy
          = y 0 * (m01 * y 1 + m02 * y 2 + m03 * y 3 + m04 * y 4) +
            y 1 * (m01 * y 0 + m12 * y 2 + m13 * y 3 + m14 * y 4) +
            y 2 * (m02 * y 0 + m12 * y 1 + m23 * y 3 + m24 * y 4) +
            y 3 * (m03 * y 0 + m13 * y 1 + m23 * y 2 + m34 * y 4) +
            y 4 * (m04 * y 0 + m14 * y 1 + m24 * y 2 + m34 * y 3) := by dsimp [qy]; ring
        _ = 0 := by rw [hr0, hr1, hr2, hr3, hr4]; ring
    have hqy : qy = 0 := (mul_eq_zero.mp h2qy).resolve_left h2
    have hev : eval x Q = 0 := by
      calc eval x Q
          = m01 * (x 0 * y 0) * (x 1 * y 1) * x 2 * x 3 * x 4 +
            m02 * (x 0 * y 0) * x 1 * (x 2 * y 2) * x 3 * x 4 +
            m03 * (x 0 * y 0) * x 1 * x 2 * (x 3 * y 3) * x 4 +
            m04 * (x 0 * y 0) * x 1 * x 2 * x 3 * (x 4 * y 4) +
            m12 * x 0 * (x 1 * y 1) * (x 2 * y 2) * x 3 * x 4 +
            m13 * x 0 * (x 1 * y 1) * x 2 * (x 3 * y 3) * x 4 +
            m14 * x 0 * (x 1 * y 1) * x 2 * x 3 * (x 4 * y 4) +
            m23 * x 0 * x 1 * (x 2 * y 2) * (x 3 * y 3) * x 4 +
            m24 * x 0 * x 1 * (x 2 * y 2) * x 3 * (x 4 * y 4) +
            m34 * x 0 * x 1 * x 2 * (x 3 * y 3) * (x 4 * y 4) := by
              rw [hQ_ev, h0, h1, h2x, h3, h4]; ring
        _ = (x 0 * x 1 * x 2 * x 3 * x 4) * qy := by dsimp [qy]; ring
        _ = 0 := by rw [hqy, mul_zero]
    refine ⟨hev, fun j => ?_⟩
    fin_cases j
    · apply (mul_eq_zero.mp ?_).resolve_left (hx 0)
      calc x 0 * eval x (pderiv 0 Q)
          = eval x Q - (m01 * (x 1 * y 1) * x 2 * x 3 * x 4 + m02 * x 1 * (x 2 * y 2) * x 3 * x 4 +
                        m03 * x 1 * x 2 * (x 3 * y 3) * x 4 + m04 * x 1 * x 2 * x 3 * (x 4 * y 4)) := by
              rw [hQ_ev, hd0, h1, h2x, h3, h4]; ring
        _ = eval x Q - (x 1 * x 2 * x 3 * x 4) * (m01 * y 1 + m02 * y 2 + m03 * y 3 + m04 * y 4) := by ring
        _ = 0 := by rw [hev, hr0]; ring
    · apply (mul_eq_zero.mp ?_).resolve_left (hx 1)
      calc x 1 * eval x (pderiv 1 Q)
          = eval x Q - (m01 * (x 0 * y 0) * x 2 * x 3 * x 4 + m12 * x 0 * (x 2 * y 2) * x 3 * x 4 +
                        m13 * x 0 * x 2 * (x 3 * y 3) * x 4 + m14 * x 0 * x 2 * x 3 * (x 4 * y 4)) := by
              rw [hQ_ev, hd1, h0, h2x, h3, h4]; ring
        _ = eval x Q - (x 0 * x 2 * x 3 * x 4) * (m01 * y 0 + m12 * y 2 + m13 * y 3 + m14 * y 4) := by ring
        _ = 0 := by rw [hev, hr1]; ring
    · apply (mul_eq_zero.mp ?_).resolve_left (hx 2)
      calc x 2 * eval x (pderiv 2 Q)
          = eval x Q - (m02 * (x 0 * y 0) * x 1 * x 3 * x 4 + m12 * x 0 * (x 1 * y 1) * x 3 * x 4 +
                        m23 * x 0 * x 1 * (x 3 * y 3) * x 4 + m24 * x 0 * x 1 * x 3 * (x 4 * y 4)) := by
              rw [hQ_ev, hd2, h0, h1, h3, h4]; ring
        _ = eval x Q - (x 0 * x 1 * x 3 * x 4) * (m02 * y 0 + m12 * y 1 + m23 * y 3 + m24 * y 4) := by ring
        _ = 0 := by rw [hev, hr2]; ring
    · apply (mul_eq_zero.mp ?_).resolve_left (hx 3)
      calc x 3 * eval x (pderiv 3 Q)
          = eval x Q - (m03 * (x 0 * y 0) * x 1 * x 2 * x 4 + m13 * x 0 * (x 1 * y 1) * x 2 * x 4 +
                        m23 * x 0 * x 1 * (x 2 * y 2) * x 4 + m34 * x 0 * x 1 * x 2 * (x 4 * y 4)) := by
              rw [hQ_ev, hd3, h0, h1, h2x, h4]; ring
        _ = eval x Q - (x 0 * x 1 * x 2 * x 4) * (m03 * y 0 + m13 * y 1 + m23 * y 2 + m34 * y 4) := by ring
        _ = 0 := by rw [hev, hr3]; ring
    · apply (mul_eq_zero.mp ?_).resolve_left (hx 4)
      calc x 4 * eval x (pderiv 4 Q)
          = eval x Q - (m04 * (x 0 * y 0) * x 1 * x 2 * x 3 + m14 * x 0 * (x 1 * y 1) * x 2 * x 3 +
                        m24 * x 0 * x 1 * (x 2 * y 2) * x 3 + m34 * x 0 * x 1 * x 2 * (x 3 * y 3)) := by
              rw [hQ_ev, hd4, h0, h1, h2x, h3]; ring
        _ = eval x Q - (x 0 * x 1 * x 2 * x 3) * (m04 * y 0 + m14 * y 1 + m24 * y 2 + m34 * y 3) := by ring
        _ = 0 := by rw [hev, hr4]; ring

def fourfoldWeightFirstSecond {F : Type*} [CommRing F] (a : Fin 5 → F) : F :=
   (a 0 - a 1) * (a 2 - a 3) * (a 2 - a 4) * (a 3 - a 4)
def fourfoldWeightFirstThird {F : Type*} [CommRing F] (a : Fin 5 → F) : F :=
  -(a 0 - a 2) * (a 1 - a 3) * (a 1 - a 4) * (a 3 - a 4)
def fourfoldWeightFirstFourth {F : Type*} [CommRing F] (a : Fin 5 → F) : F :=
   (a 0 - a 3) * (a 1 - a 2) * (a 1 - a 4) * (a 2 - a 4)
def fourfoldWeightFirstFifth {F : Type*} [CommRing F] (a : Fin 5 → F) : F :=
  -(a 0 - a 4) * (a 1 - a 2) * (a 1 - a 3) * (a 2 - a 3)
def fourfoldWeightSecondThird {F : Type*} [CommRing F] (a : Fin 5 → F) : F :=
   (a 1 - a 2) * (a 0 - a 3) * (a 0 - a 4) * (a 3 - a 4)
def fourfoldWeightSecondFourth {F : Type*} [CommRing F] (a : Fin 5 → F) : F :=
  -(a 1 - a 3) * (a 0 - a 2) * (a 0 - a 4) * (a 2 - a 4)
def fourfoldWeightSecondFifth {F : Type*} [CommRing F] (a : Fin 5 → F) : F :=
   (a 1 - a 4) * (a 0 - a 2) * (a 0 - a 3) * (a 2 - a 3)
def fourfoldWeightThirdFourth {F : Type*} [CommRing F] (a : Fin 5 → F) : F :=
   (a 2 - a 3) * (a 0 - a 1) * (a 0 - a 4) * (a 1 - a 4)
def fourfoldWeightThirdFifth {F : Type*} [CommRing F] (a : Fin 5 → F) : F :=
  -(a 2 - a 4) * (a 0 - a 1) * (a 0 - a 3) * (a 1 - a 3)
def fourfoldWeightFourthFifth {F : Type*} [CommRing F] (a : Fin 5 → F) : F :=
   (a 3 - a 4) * (a 0 - a 1) * (a 0 - a 2) * (a 1 - a 2)

noncomputable def fourfoldCremonaGenerator {F : Type*} [CommRing F] (a : Fin 5 → F) : MvPolynomial (Fin 5) F :=
  squarefreeCubicFive (fourfoldWeightFirstSecond a) (fourfoldWeightFirstThird a) (fourfoldWeightFirstFourth a) (fourfoldWeightFirstFifth a)
               (fourfoldWeightSecondThird a) (fourfoldWeightSecondFourth a) (fourfoldWeightSecondFifth a) (fourfoldWeightThirdFourth a) (fourfoldWeightThirdFifth a) (fourfoldWeightFourthFifth a)

lemma fourfoldWeight_annihilates_unit_and_reciprocal {F : Type*} [CommRing F] (a : Fin 5 → F) :
    (fourfoldWeightFirstSecond a + fourfoldWeightFirstThird a + fourfoldWeightFirstFourth a + fourfoldWeightFirstFifth a = 0 ∧
     fourfoldWeightFirstSecond a + fourfoldWeightSecondThird a + fourfoldWeightSecondFourth a + fourfoldWeightSecondFifth a = 0 ∧
     fourfoldWeightFirstThird a + fourfoldWeightSecondThird a + fourfoldWeightThirdFourth a + fourfoldWeightThirdFifth a = 0 ∧
     fourfoldWeightFirstFourth a + fourfoldWeightSecondFourth a + fourfoldWeightThirdFourth a + fourfoldWeightFourthFifth a = 0 ∧
     fourfoldWeightFirstFifth a + fourfoldWeightSecondFifth a + fourfoldWeightThirdFifth a + fourfoldWeightFourthFifth a = 0) ∧
    (fourfoldWeightFirstSecond a * a 1 + fourfoldWeightFirstThird a * a 2 + fourfoldWeightFirstFourth a * a 3 + fourfoldWeightFirstFifth a * a 4 = 0 ∧
     fourfoldWeightFirstSecond a * a 0 + fourfoldWeightSecondThird a * a 2 + fourfoldWeightSecondFourth a * a 3 + fourfoldWeightSecondFifth a * a 4 = 0 ∧
     fourfoldWeightFirstThird a * a 0 + fourfoldWeightSecondThird a * a 1 + fourfoldWeightThirdFourth a * a 3 + fourfoldWeightThirdFifth a * a 4 = 0 ∧
     fourfoldWeightFirstFourth a * a 0 + fourfoldWeightSecondFourth a * a 1 + fourfoldWeightThirdFourth a * a 2 + fourfoldWeightFourthFifth a * a 4 = 0 ∧
     fourfoldWeightFirstFifth a * a 0 + fourfoldWeightSecondFifth a * a 1 + fourfoldWeightThirdFifth a * a 2 + fourfoldWeightFourthFifth a * a 3 = 0) := by
  dsimp [fourfoldWeightFirstSecond, fourfoldWeightFirstThird, fourfoldWeightFirstFourth, fourfoldWeightFirstFifth, fourfoldWeightSecondThird, fourfoldWeightSecondFourth, fourfoldWeightSecondFifth, fourfoldWeightThirdFourth, fourfoldWeightThirdFifth, fourfoldWeightFourthFifth]
  refine ⟨⟨by ring, by ring, by ring, by ring, by ring⟩,
          ⟨by ring, by ring, by ring, by ring, by ring⟩⟩

lemma fourfold_reciprocal_zero_of_leading_weight_zero {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {a : Fin 5 → F} (ha : ∀ i j : Fin 5, i ≠ j → a i ≠ a j)
    {m01 m02 m03 m04 m12 m13 m14 m23 m24 m34 : F} (hm01 : m01 = 0)
    (he1 : m01 + m02 + m03 + m04 = 0 ∧
           m01 + m12 + m13 + m14 = 0 ∧
           m02 + m12 + m23 + m24 = 0 ∧
           m03 + m13 + m23 + m34 = 0 ∧
           m04 + m14 + m24 + m34 = 0)
    (hea : m01 * a 1 + m02 * a 2 + m03 * a 3 + m04 * a 4 = 0 ∧
           m01 * a 0 + m12 * a 2 + m13 * a 3 + m14 * a 4 = 0 ∧
           m02 * a 0 + m12 * a 1 + m23 * a 3 + m24 * a 4 = 0 ∧
           m03 * a 0 + m13 * a 1 + m23 * a 2 + m34 * a 4 = 0 ∧
           m04 * a 0 + m14 * a 1 + m24 * a 2 + m34 * a 3 = 0) :
    m02 = 0 ∧ m03 = 0 ∧ m04 = 0 ∧ m12 = 0 ∧ m13 = 0 ∧ m14 = 0 ∧ m23 = 0 ∧ m24 = 0 ∧ m34 = 0 := by
  rcases he1 with ⟨e10, e11, e12, e13, e14⟩
  rcases hea with ⟨ea0, ea1, ea2, ea3, _⟩
  let b : Fin 5 → F := fun i => a i - a 4
  have hb0 : b 0 ≠ 0 := sub_ne_zero.mpr (ha 0 4 (by decide))
  have hb1 : b 1 ≠ 0 := sub_ne_zero.mpr (ha 1 4 (by decide))
  have hb2 : b 2 ≠ 0 := sub_ne_zero.mpr (ha 2 4 (by decide))
  have hb3 : b 3 ≠ 0 := sub_ne_zero.mpr (ha 3 4 (by decide))
  let u01 := b 0 * b 1 * m01
  let u02 := b 0 * b 2 * m02
  let u03 := b 0 * b 3 * m03
  let u12 := b 1 * b 2 * m12
  let u13 := b 1 * b 3 * m13
  let u23 := b 2 * b 3 * m23
  have hu01 : u01 = 0 := by simp [u01, hm01]
  have hu0 : u01 + u02 + u03 = 0 := by
    calc u01 + u02 + u03 = b 0 * ((m01 * a 1 + m02 * a 2 + m03 * a 3 + m04 * a 4) -
        a 4 * (m01 + m02 + m03 + m04)) := by dsimp [u01, u02, u03, b]; ring
      _ = 0 := by rw [ea0, e10]; ring
  have hu1 : u01 + u12 + u13 = 0 := by
    calc u01 + u12 + u13 = b 1 * ((m01 * a 0 + m12 * a 2 + m13 * a 3 + m14 * a 4) -
        a 4 * (m01 + m12 + m13 + m14)) := by dsimp [u01, u12, u13, b]; ring
      _ = 0 := by rw [ea1, e11]; ring
  have hu2 : u02 + u12 + u23 = 0 := by
    calc u02 + u12 + u23 = b 2 * ((m02 * a 0 + m12 * a 1 + m23 * a 3 + m24 * a 4) -
        a 4 * (m02 + m12 + m23 + m24)) := by dsimp [u02, u12, u23, b]; ring
      _ = 0 := by rw [ea2, e12]; ring
  have hu3 : u03 + u13 + u23 = 0 := by
    calc u03 + u13 + u23 = b 3 * ((m03 * a 0 + m13 * a 1 + m23 * a 2 + m34 * a 4) -
        a 4 * (m03 + m13 + m23 + m34)) := by dsimp [u03, u13, u23, b]; ring
      _ = 0 := by rw [ea3, e13]; ring
  have h2u23 : (2 : F) * (u01 - u23) = 0 := by
    calc (2 : F) * (u01 - u23)
        = (u01 + u02 + u03) + (u01 + u12 + u13) - (u02 + u12 + u23) - (u03 + u13 + u23) := by ring
      _ = 0 := by rw [hu0, hu1, hu2, hu3]; ring
  have hu23 : u23 = 0 := by
    have := (mul_eq_zero.mp h2u23).resolve_left h2
    rw [hu01, zero_sub, neg_eq_zero] at this; exact this
  have hu03 : u03 = -u02 := by
    have : 0 + u02 + u03 = 0 := hu01 ▸ hu0
    calc u03 = (0 + u02 + u03) - u02 := by ring
      _ = -u02 := by rw [this]; ring
  have hu12 : u12 = -u02 := by
    have : u02 + u12 + 0 = 0 := hu23 ▸ hu2
    calc u12 = (u02 + u12 + 0) - u02 := by ring
      _ = -u02 := by rw [this]; ring
  have hu13 : u13 = u02 := by
    have htmp : -u02 + u13 = 0 := by simpa [hu01, hu12] using hu1
    calc u13 = (-u02 + u13) + u02 := by ring
      _ = u02 := by rw [htmp, zero_add]
  have h2sum : (2 : F) * (m01 + m02 + m03 + m12 + m13 + m23) = 0 := by
    calc (2 : F) * (m01 + m02 + m03 + m12 + m13 + m23)
        = (m01 + m02 + m03 + m04) + (m01 + m12 + m13 + m14) +
          (m02 + m12 + m23 + m24) + (m03 + m13 + m23 + m34) -
          (m04 + m14 + m24 + m34) := by ring
      _ = 0 := by rw [e10, e11, e12, e13, e14]; ring
  have hsum : m01 + m02 + m03 + m12 + m13 + m23 = 0 :=
    (mul_eq_zero.mp h2sum).resolve_left h2
  have hu02_rel : (a 0 - a 1) * (a 2 - a 3) * u02 = 0 := by
    calc (a 0 - a 1) * (a 2 - a 3) * u02
        = b 2 * b 3 * 0 + b 1 * b 3 * u02 + b 1 * b 2 * (-u02) +
          b 0 * b 3 * (-u02) + b 0 * b 2 * u02 + b 0 * b 1 * 0 := by dsimp [b]; ring
      _ = b 2 * b 3 * u01 + b 1 * b 3 * u02 + b 1 * b 2 * u03 +
          b 0 * b 3 * u12 + b 0 * b 2 * u13 + b 0 * b 1 * u23 := by
            rw [hu01, hu03, hu12, hu13, hu23]
      _ = b 0 * b 1 * b 2 * b 3 * (m01 + m02 + m03 + m12 + m13 + m23) := by
            dsimp [u01, u02, u03, u12, u13, u23]; ring
      _ = 0 := by rw [hsum, mul_zero]
  have ha01 : a 0 - a 1 ≠ 0 := sub_ne_zero.mpr (ha 0 1 (by decide))
  have ha23 : a 2 - a 3 ≠ 0 := sub_ne_zero.mpr (ha 2 3 (by decide))
  have hu02 : u02 = 0 :=
    (mul_eq_zero.mp hu02_rel).resolve_left (mul_ne_zero ha01 ha23)
  have hm02 : m02 = 0 := (mul_eq_zero.mp hu02).resolve_left (mul_ne_zero hb0 hb2)
  have hm03 : m03 = 0 := (mul_eq_zero.mp (by rw [hu03, hu02, neg_zero] : u03 = 0)).resolve_left (mul_ne_zero hb0 hb3)
  have hm12 : m12 = 0 := (mul_eq_zero.mp (by rw [hu12, hu02, neg_zero] : u12 = 0)).resolve_left (mul_ne_zero hb1 hb2)
  have hm13 : m13 = 0 := (mul_eq_zero.mp (by rw [hu13, hu02] : u13 = 0)).resolve_left (mul_ne_zero hb1 hb3)
  have hm23 : m23 = 0 := (mul_eq_zero.mp hu23).resolve_left (mul_ne_zero hb2 hb3)
  have hm04 : m04 = 0 := by rw [hm01, hm02, hm03] at e10; simpa using e10
  have hm14 : m14 = 0 := by rw [hm01, hm12, hm13] at e11; simpa using e11
  have hm24 : m24 = 0 := by rw [hm02, hm12, hm23] at e12; simpa using e12
  have hm34 : m34 = 0 := by rw [hm03, hm13, hm23] at e13; simpa using e13
  exact ⟨hm02, hm03, hm04, hm12, hm13, hm14, hm23, hm24, hm34⟩

lemma fourfoldWeight_kernel_eq_span {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {a : Fin 5 → F} (ha : ∀ i j : Fin 5, i ≠ j → a i ≠ a j)
    {z : Fin 5 → F}
    (hz : fourfoldWeightFirstSecond a * z 1 + fourfoldWeightFirstThird a * z 2 + fourfoldWeightFirstFourth a * z 3 + fourfoldWeightFirstFifth a * z 4 = 0 ∧
          fourfoldWeightFirstSecond a * z 0 + fourfoldWeightSecondThird a * z 2 + fourfoldWeightSecondFourth a * z 3 + fourfoldWeightSecondFifth a * z 4 = 0 ∧
          fourfoldWeightFirstThird a * z 0 + fourfoldWeightSecondThird a * z 1 + fourfoldWeightThirdFourth a * z 3 + fourfoldWeightThirdFifth a * z 4 = 0 ∧
          fourfoldWeightFirstFourth a * z 0 + fourfoldWeightSecondFourth a * z 1 + fourfoldWeightThirdFourth a * z 2 + fourfoldWeightFourthFifth a * z 4 = 0 ∧
          fourfoldWeightFirstFifth a * z 0 + fourfoldWeightSecondFifth a * z 1 + fourfoldWeightThirdFifth a * z 2 + fourfoldWeightFourthFifth a * z 3 = 0) :
    ∃ lam mu : F, ∀ j : Fin 5, z j = lam + mu * a j := by
  have ha34 : a 3 - a 4 ≠ 0 := sub_ne_zero.mpr (ha 3 4 (by decide))
  let mu : F := (z 3 - z 4) * (a 3 - a 4)⁻¹
  let lam : F := z 4 - mu * a 4
  let w : Fin 5 → F := fun j => z j - (lam + mu * a j)
  have hw4 : w 4 = 0 := by dsimp [w, lam]; ring
  have hw3 : w 3 = 0 := by
    dsimp [w, lam, mu]
    have hinv : (a 3 - a 4) * (a 3 - a 4)⁻¹ = 1 := mul_inv_cancel₀ ha34
    calc z 3 - (z 4 - (z 3 - z 4) * (a 3 - a 4)⁻¹ * a 4 + (z 3 - z 4) * (a 3 - a 4)⁻¹ * a 3)
        = (z 3 - z 4) * (1 - (a 3 - a 4) * (a 3 - a 4)⁻¹) := by ring
      _ = 0 := by rw [hinv]; ring
  have hga := fourfoldWeight_annihilates_unit_and_reciprocal a
  rcases hga with ⟨⟨g10, g11, g12, _, _⟩, ⟨ga0, ga1, ga2, _, _⟩⟩
  rcases hz with ⟨z0, z1, z2, _, _⟩
  have hw_eq0 : fourfoldWeightFirstSecond a * w 1 + fourfoldWeightFirstThird a * w 2 = 0 := by
    calc fourfoldWeightFirstSecond a * w 1 + fourfoldWeightFirstThird a * w 2
        = fourfoldWeightFirstSecond a * w 1 + fourfoldWeightFirstThird a * w 2 + fourfoldWeightFirstFourth a * w 3 + fourfoldWeightFirstFifth a * w 4 := by rw [hw3, hw4]; ring
      _ = (fourfoldWeightFirstSecond a * z 1 + fourfoldWeightFirstThird a * z 2 + fourfoldWeightFirstFourth a * z 3 + fourfoldWeightFirstFifth a * z 4) -
          lam * (fourfoldWeightFirstSecond a + fourfoldWeightFirstThird a + fourfoldWeightFirstFourth a + fourfoldWeightFirstFifth a) -
          mu * (fourfoldWeightFirstSecond a * a 1 + fourfoldWeightFirstThird a * a 2 + fourfoldWeightFirstFourth a * a 3 + fourfoldWeightFirstFifth a * a 4) := by dsimp [w]; ring
      _ = 0 := by rw [z0, g10, ga0]; ring
  have hw_eq1 : fourfoldWeightFirstSecond a * w 0 + fourfoldWeightSecondThird a * w 2 = 0 := by
    calc fourfoldWeightFirstSecond a * w 0 + fourfoldWeightSecondThird a * w 2
        = fourfoldWeightFirstSecond a * w 0 + fourfoldWeightSecondThird a * w 2 + fourfoldWeightSecondFourth a * w 3 + fourfoldWeightSecondFifth a * w 4 := by rw [hw3, hw4]; ring
      _ = (fourfoldWeightFirstSecond a * z 0 + fourfoldWeightSecondThird a * z 2 + fourfoldWeightSecondFourth a * z 3 + fourfoldWeightSecondFifth a * z 4) -
          lam * (fourfoldWeightFirstSecond a + fourfoldWeightSecondThird a + fourfoldWeightSecondFourth a + fourfoldWeightSecondFifth a) -
          mu * (fourfoldWeightFirstSecond a * a 0 + fourfoldWeightSecondThird a * a 2 + fourfoldWeightSecondFourth a * a 3 + fourfoldWeightSecondFifth a * a 4) := by dsimp [w]; ring
      _ = 0 := by rw [z1, g11, ga1]; ring
  have hw_eq2 : fourfoldWeightFirstThird a * w 0 + fourfoldWeightSecondThird a * w 1 = 0 := by
    calc fourfoldWeightFirstThird a * w 0 + fourfoldWeightSecondThird a * w 1
        = fourfoldWeightFirstThird a * w 0 + fourfoldWeightSecondThird a * w 1 + fourfoldWeightThirdFourth a * w 3 + fourfoldWeightThirdFifth a * w 4 := by rw [hw3, hw4]; ring
      _ = (fourfoldWeightFirstThird a * z 0 + fourfoldWeightSecondThird a * z 1 + fourfoldWeightThirdFourth a * z 3 + fourfoldWeightThirdFifth a * z 4) -
          lam * (fourfoldWeightFirstThird a + fourfoldWeightSecondThird a + fourfoldWeightThirdFourth a + fourfoldWeightThirdFifth a) -
          mu * (fourfoldWeightFirstThird a * a 0 + fourfoldWeightSecondThird a * a 1 + fourfoldWeightThirdFourth a * a 3 + fourfoldWeightThirdFifth a * a 4) := by dsimp [w]; ring
      _ = 0 := by rw [z2, g12, ga2]; ring
  have hg01_nz : fourfoldWeightFirstSecond a ≠ 0 := by
    dsimp [fourfoldWeightFirstSecond]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (sub_ne_zero.mpr (ha 0 1 (by decide))) (sub_ne_zero.mpr (ha 2 3 (by decide))))
      (sub_ne_zero.mpr (ha 2 4 (by decide)))) (sub_ne_zero.mpr (ha 3 4 (by decide)))
  have hg02_nz : fourfoldWeightFirstThird a ≠ 0 := by
    dsimp [fourfoldWeightFirstThird]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (neg_ne_zero.mpr (sub_ne_zero.mpr (ha 0 2 (by decide))))
      (sub_ne_zero.mpr (ha 1 3 (by decide))))
      (sub_ne_zero.mpr (ha 1 4 (by decide)))) (sub_ne_zero.mpr (ha 3 4 (by decide)))
  have hg12_nz : fourfoldWeightSecondThird a ≠ 0 := by
    dsimp [fourfoldWeightSecondThird]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (sub_ne_zero.mpr (ha 1 2 (by decide))) (sub_ne_zero.mpr (ha 0 3 (by decide))))
      (sub_ne_zero.mpr (ha 0 4 (by decide)))) (sub_ne_zero.mpr (ha 3 4 (by decide)))
  have h2w2 : (2 : F) * fourfoldWeightFirstThird a * fourfoldWeightSecondThird a * w 2 = 0 := by
    calc (2 : F) * fourfoldWeightFirstThird a * fourfoldWeightSecondThird a * w 2
        = fourfoldWeightSecondThird a * (fourfoldWeightFirstSecond a * w 1 + fourfoldWeightFirstThird a * w 2) +
          fourfoldWeightFirstThird a * (fourfoldWeightFirstSecond a * w 0 + fourfoldWeightSecondThird a * w 2) -
          fourfoldWeightFirstSecond a * (fourfoldWeightFirstThird a * w 0 + fourfoldWeightSecondThird a * w 1) := by ring
      _ = 0 := by rw [hw_eq0, hw_eq1, hw_eq2]; ring
  have hw2 : w 2 = 0 :=
    (mul_eq_zero.mp h2w2).resolve_left (mul_ne_zero (mul_ne_zero h2 hg02_nz) hg12_nz)
  have hw1 : w 1 = 0 := by
    rw [hw2, mul_zero, add_zero] at hw_eq0
    exact (mul_eq_zero.mp hw_eq0).resolve_left hg01_nz
  have hw0 : w 0 = 0 := by
    rw [hw2, mul_zero, add_zero] at hw_eq1
    exact (mul_eq_zero.mp hw_eq1).resolve_left hg01_nz
  refine ⟨lam, mu, fun j => ?_⟩
  have hwj : w j = 0 := by fin_cases j <;> assumption
  dsimp [w] at hwj
  exact sub_eq_zero.mp hwj

def lagrangeNormalRationalMatrixFive {F : Type*} [CommRing F] (a : Fin 5 → F) : Matrix (Fin 5) (Fin 5) F :=
  fun j u =>
    let o : Fin 4 → F := fun r => a (j.succAbove r)
    match u.1 with
    | 0 => 1
    | 1 => o 0 + o 1 + o 2 + o 3
    | 2 => o 0 * o 1 + o 0 * o 2 + o 0 * o 3 + o 1 * o 2 + o 1 * o 3 + o 2 * o 3
    | 3 => o 0 * o 1 * o 2 + o 0 * o 1 * o 3 + o 0 * o 2 * o 3 + o 1 * o 2 * o 3
    | _ => o 0 * o 1 * o 2 * o 3

lemma lagrangeNormalRationalMatrixFive_mulVec_normalRational {F : Type*} [CommRing F]
    (a : Fin 5 → F) (S T : F) (j : Fin 5) :
    Matrix.mulVec (lagrangeNormalRationalMatrixFive a) (normalRationalHomPoint 5 S T) j =
    ∏ r : Fin 4, (S + a (j.succAbove r) * T) := by
  change (∑ u : Fin 5, lagrangeNormalRationalMatrixFive a j u * normalRationalHomPoint 5 S T u) = _
  rw [Fin.sum_univ_five, Fin.prod_univ_four]
  simp only [lagrangeNormalRationalMatrixFive, normalRationalHomPoint]
  norm_num; ring

lemma simplexFrame_fourfold_liesOnProjectiveNRC_of_reciprocal_span {F : Type*} [Field F]
    {m : ℕ} (hm : 7 ≤ m) {w : Fin m → Fin 5 → F}
    (hbasis : ∀ j : Fin 5, w ⟨j.1, by omega⟩ = Pi.single j 1)
    (hnz : ∀ (r : Fin m), 5 ≤ r.1 → ∀ j : Fin 5, w r j ≠ 0)
    {a : Fin 5 → F} (ha : ∀ i j : Fin 5, i ≠ j → a i ≠ a j)
    (hspan : ∀ (r : Fin m), 5 ≤ r.1 → ∃ lam mu : F, ∀ j : Fin 5, (w r j)⁻¹ = lam + mu * a j) :
    LiesOnProjectiveNRC w := by
  let G := lagrangeNormalRationalMatrixFive a
  let d : Fin 5 → F := fun i => ∏ r : Fin 4, (-a i + a (i.succAbove r) * 1)
  have hd_nz : ∀ i : Fin 5, d i ≠ 0 := by
    intro i
    apply Finset.prod_ne_zero_iff.mpr
    intro r _
    have hne : a (i.succAbove r) - a i ≠ 0 :=
      sub_ne_zero.mpr (ha (i.succAbove r) i (Fin.succAbove_ne i r))
    simpa [sub_eq_add_neg, add_comm] using hne
  let N : Matrix (Fin 5) (Fin 5) F := fun u i => normalRationalHomPoint 5 (-a i) 1 u
  have hGN : G * N = Matrix.diagonal d := by
    ext j i
    change Matrix.mulVec G (normalRationalHomPoint 5 (-a i) 1) j = Matrix.diagonal d j i
    rw [lagrangeNormalRationalMatrixFive_mulVec_normalRational]
    by_cases hji : j = i
    · subst hji; simp [d]
    · rw [Matrix.diagonal_apply_ne _ hji]
      have hprod5 : (∏ l : Fin 5, (-a i + a l * 1)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_; ring
      rw [Fin.prod_univ_succAbove (fun l => -a i + a l * 1) j] at hprod5
      have hfac : -a i + a j * 1 ≠ 0 := by
        have := sub_ne_zero.mpr (ha j i hji)
        simpa [sub_eq_add_neg, add_comm] using this
      exact (mul_eq_zero.mp hprod5).resolve_left hfac
  have hG_unit : IsUnit G.det := by
    rw [isUnit_iff_ne_zero]
    intro hG0
    have hGN0 : (G * N).det = 0 := by rw [Matrix.det_mul, hG0, zero_mul]
    rw [hGN, Matrix.det_diagonal] at hGN0
    exact (Finset.prod_ne_zero_iff.mpr fun i _ => hd_nz i) hGN0
  let g : Matrix.GeneralLinearGroup (Fin 5) F := ((Matrix.isUnit_iff_isUnit_det G).mpr hG_unit).unit
  have hg_coe : g.1 = G := rfl
  classical
  let s : Fin m → F := fun i =>
    if hi : 5 ≤ i.1 then (hspan i hi).choose else -a ⟨i.1, by omega⟩
  let t : Fin m → F := fun i =>
    if hi : 5 ≤ i.1 then (hspan i hi).choose_spec.choose else 1
  let c : Fin m → Fˣ := fun i =>
    if hi : 5 ≤ i.1 then
      Units.mk0 (∏ l : Fin 5, w i l) (Finset.prod_ne_zero_iff.mpr fun l _ => hnz i hi l)
    else
      Units.mk0 (d ⟨i.1, by omega⟩)⁻¹ (inv_ne_zero (hd_nz ⟨i.1, by omega⟩))
  refine ⟨g, c, s, t, ?_, ?_⟩
  · intro i
    by_cases hi : 5 ≤ i.1
    · simp only [s, t, hi, ↓reduceDIte]
      have hspec : (w i 0)⁻¹ = s i + t i * a 0 := by
        simp only [s, t, hi, ↓reduceDIte]
        exact (hspan i hi).choose_spec.choose_spec 0
      by_contra hboth
      have hs0 : s i = 0 := by simp only [s, hi, ↓reduceDIte]; tauto
      have ht0 : t i = 0 := by simp only [t, hi, ↓reduceDIte]; tauto
      rw [hs0, ht0] at hspec
      norm_num at hspec
      exact hnz i hi 0 hspec
    · simp [t, hi]
  · intro i
    by_cases hi : 5 ≤ i.1
    · funext j
      simp only [c, s, t, hi, ↓reduceDIte, Units.val_mk0, hg_coe, Pi.smul_apply, smul_eq_mul]
      rw [lagrangeNormalRationalMatrixFive_mulVec_normalRational]
      have hspec := (hspan i hi).choose_spec.choose_spec
      have heq_p : (∏ r : Fin 4, ((hspan i hi).choose + a (j.succAbove r) * (hspan i hi).choose_spec.choose)) =
          ∏ r : Fin 4, (w i (j.succAbove r))⁻¹ := by
        refine Finset.prod_congr rfl fun r _ => ?_
        rw [hspec (j.succAbove r)]; ring
      rw [heq_p]
      have hfull : (∏ l : Fin 5, w i l) = w i j * ∏ r : Fin 4, w i (j.succAbove r) :=
        Fin.prod_univ_succAbove (fun l => w i l) j
      have hinv_p : (∏ r : Fin 4, w i (j.succAbove r)) * (∏ r : Fin 4, (w i (j.succAbove r))⁻¹) = 1 := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun r _ => mul_inv_cancel₀ (hnz i hi (j.succAbove r))
      calc w i j = w i j * ((∏ r : Fin 4, w i (j.succAbove r)) * (∏ r : Fin 4, (w i (j.succAbove r))⁻¹)) := by
            rw [hinv_p, mul_one]
        _ = (∏ l : Fin 5, w i l) * ∏ r : Fin 4, (w i (j.succAbove r))⁻¹ := by
            rw [hfull]; ring
    · have hilt : i.1 < 5 := by omega
      let i5 : Fin 5 := ⟨i.1, hilt⟩
      have hi_eq : i = ⟨i5.1, by omega⟩ := Fin.ext rfl
      funext j
      have hwij : w i j = (Pi.single i5 (1 : F) : Fin 5 → F) j := by
        rw [hi_eq, hbasis i5]
      rw [hwij]
      simp only [c, s, t, hi, ↓reduceDIte, Units.val_mk0, hg_coe, Pi.smul_apply, smul_eq_mul]
      have hcol : Matrix.mulVec G (normalRationalHomPoint 5 (-a i5) 1) j = Matrix.diagonal d j i5 := by
        rw [← hGN]; rfl
      have hfin_i : (⟨i.1, hilt⟩ : Fin 5) = i5 := rfl
      rw [hfin_i, hcol]
      by_cases hji : j = i5
      · subst hji; simp [inv_mul_cancel₀ (hd_nz i5)]
      · rw [Matrix.diagonal_apply_ne _ hji, mul_zero]
        exact (@pi_single_one_ne F _ _ 5 i5 j hji)

lemma fourfold_simplex_mem_eq_smul_cremonaGenerator {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {m : ℕ} (hm : 7 ≤ m) {w : Fin m → Fin 5 → F}
    (hw : IsSimplexFrameArc (by omega : 6 ≤ m) w)
    {P : MvPolynomial (Fin 5) F} (hP : P ∈ CubicHasseJetNullspace w) :
    let a : Fin 5 → F := fun j => (w ⟨6, by omega⟩ j)⁻¹
    let d01 : Fin 5 →₀ ℕ := Finsupp.single 2 1 + Finsupp.single 3 1 + Finsupp.single 4 1
    P = (P.coeff d01 * (fourfoldWeightFirstSecond a)⁻¹) • fourfoldCremonaGenerator a := by
  intro a d01
  have ha : ∀ i j : Fin 5, i ≠ j → a i ≠ a j := by
    intro i j hij heq
    exact hw.coord_pairwise_ne ⟨6, by omega⟩ (by show 5 + 1 ≤ 6; omega) i j hij (inv_injective heq)
  have hg01_nz : fourfoldWeightFirstSecond a ≠ 0 := by
    dsimp [fourfoldWeightFirstSecond]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (sub_ne_zero.mpr (ha 0 1 (by decide))) (sub_ne_zero.mpr (ha 2 3 (by decide))))
      (sub_ne_zero.mpr (ha 2 4 (by decide)))) (sub_ne_zero.mpr (ha 3 4 (by decide)))
  let d02 : Fin 5 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 3 1 + Finsupp.single 4 1
  let d03 : Fin 5 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 2 1 + Finsupp.single 4 1
  let d04 : Fin 5 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 2 1 + Finsupp.single 3 1
  let d12 : Fin 5 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 3 1 + Finsupp.single 4 1
  let d13 : Fin 5 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 2 1 + Finsupp.single 4 1
  let d14 : Fin 5 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 2 1 + Finsupp.single 3 1
  let d23 : Fin 5 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 4 1
  let d24 : Fin 5 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 3 1
  let d34 : Fin 5 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1
  have hP_dec : P = squarefreeCubicFive (P.coeff d01) (P.coeff d02) (P.coeff d03) (P.coeff d04)
                                 (P.coeff d12) (P.coeff d13) (P.coeff d14)
                                 (P.coeff d23) (P.coeff d24) (P.coeff d34) :=
    squarefreeCubicFive_decomp_of_basis_jet (by omega) hw.basis_pts hP
  have h5_jet := hP.2 ⟨5, by omega⟩
  rw [hP_dec] at h5_jet
  have h1_nz : ∀ i : Fin 5, w ⟨5, by omega⟩ i ≠ 0 := hw.coord_ne_zero ⟨5, by omega⟩ (le_refl 5)
  have he1_raw := (squarefreeCubicFive_jet_iff_reciprocal h2 _ _ _ _ _ _ _ _ _ _ h1_nz).mp h5_jet
  have hy5 : ∀ i : Fin 5, (w ⟨5, by omega⟩ i)⁻¹ = 1 := by
    intro i; rw [congrFun hw.unit_pt i, inv_one]
  dsimp only at he1_raw
  simp only [hy5, mul_one] at he1_raw
  have h6_jet := hP.2 ⟨6, by omega⟩
  rw [hP_dec] at h6_jet
  have h6_nz : ∀ i : Fin 5, w ⟨6, by omega⟩ i ≠ 0 := hw.coord_ne_zero ⟨6, by omega⟩ (by show 5 ≤ 6; omega)
  have hea_raw := (squarefreeCubicFive_jet_iff_reciprocal h2 _ _ _ _ _ _ _ _ _ _ h6_nz).mp h6_jet
  dsimp only at hea_raw
  change (P.coeff d01 * a 1 + P.coeff d02 * a 2 + P.coeff d03 * a 3 + P.coeff d04 * a 4 = 0 ∧
          P.coeff d01 * a 0 + P.coeff d12 * a 2 + P.coeff d13 * a 3 + P.coeff d14 * a 4 = 0 ∧
          P.coeff d02 * a 0 + P.coeff d12 * a 1 + P.coeff d23 * a 3 + P.coeff d24 * a 4 = 0 ∧
          P.coeff d03 * a 0 + P.coeff d13 * a 1 + P.coeff d23 * a 2 + P.coeff d34 * a 4 = 0 ∧
          P.coeff d04 * a 0 + P.coeff d14 * a 1 + P.coeff d24 * a 2 + P.coeff d34 * a 3 = 0) at hea_raw
  let lam := P.coeff d01 * (fourfoldWeightFirstSecond a)⁻¹
  have hga := fourfoldWeight_annihilates_unit_and_reciprocal a
  rcases hga with ⟨⟨g10, g11, g12, g13, g14⟩, ⟨ga0, ga1, ga2, ga3, ga4⟩⟩
  rcases he1_raw with ⟨e10, e11, e12, e13, e14⟩
  rcases hea_raw with ⟨ea0, ea1, ea2, ea3, ea4⟩
  have hm01' : P.coeff d01 - lam * fourfoldWeightFirstSecond a = 0 := by
    dsimp [lam]; rw [mul_assoc, inv_mul_cancel₀ hg01_nz, mul_one, sub_self]
  have hzeros := fourfold_reciprocal_zero_of_leading_weight_zero (a := a) h2 ha
    (m01 := P.coeff d01 - lam * fourfoldWeightFirstSecond a) (m02 := P.coeff d02 - lam * fourfoldWeightFirstThird a)
    (m03 := P.coeff d03 - lam * fourfoldWeightFirstFourth a) (m04 := P.coeff d04 - lam * fourfoldWeightFirstFifth a)
    (m12 := P.coeff d12 - lam * fourfoldWeightSecondThird a) (m13 := P.coeff d13 - lam * fourfoldWeightSecondFourth a)
    (m14 := P.coeff d14 - lam * fourfoldWeightSecondFifth a) (m23 := P.coeff d23 - lam * fourfoldWeightThirdFourth a)
    (m24 := P.coeff d24 - lam * fourfoldWeightThirdFifth a) (m34 := P.coeff d34 - lam * fourfoldWeightFourthFifth a) hm01'
    ⟨by calc (P.coeff d01 - lam * fourfoldWeightFirstSecond a) + (P.coeff d02 - lam * fourfoldWeightFirstThird a) + (P.coeff d03 - lam * fourfoldWeightFirstFourth a) + (P.coeff d04 - lam * fourfoldWeightFirstFifth a)
            = (P.coeff d01 + P.coeff d02 + P.coeff d03 + P.coeff d04) - lam * (fourfoldWeightFirstSecond a + fourfoldWeightFirstThird a + fourfoldWeightFirstFourth a + fourfoldWeightFirstFifth a) := by ring
          _ = 0 := by rw [e10, g10]; ring,
     by calc (P.coeff d01 - lam * fourfoldWeightFirstSecond a) + (P.coeff d12 - lam * fourfoldWeightSecondThird a) + (P.coeff d13 - lam * fourfoldWeightSecondFourth a) + (P.coeff d14 - lam * fourfoldWeightSecondFifth a)
            = (P.coeff d01 + P.coeff d12 + P.coeff d13 + P.coeff d14) - lam * (fourfoldWeightFirstSecond a + fourfoldWeightSecondThird a + fourfoldWeightSecondFourth a + fourfoldWeightSecondFifth a) := by ring
          _ = 0 := by rw [e11, g11]; ring,
     by calc (P.coeff d02 - lam * fourfoldWeightFirstThird a) + (P.coeff d12 - lam * fourfoldWeightSecondThird a) + (P.coeff d23 - lam * fourfoldWeightThirdFourth a) + (P.coeff d24 - lam * fourfoldWeightThirdFifth a)
            = (P.coeff d02 + P.coeff d12 + P.coeff d23 + P.coeff d24) - lam * (fourfoldWeightFirstThird a + fourfoldWeightSecondThird a + fourfoldWeightThirdFourth a + fourfoldWeightThirdFifth a) := by ring
          _ = 0 := by rw [e12, g12]; ring,
     by calc (P.coeff d03 - lam * fourfoldWeightFirstFourth a) + (P.coeff d13 - lam * fourfoldWeightSecondFourth a) + (P.coeff d23 - lam * fourfoldWeightThirdFourth a) + (P.coeff d34 - lam * fourfoldWeightFourthFifth a)
            = (P.coeff d03 + P.coeff d13 + P.coeff d23 + P.coeff d34) - lam * (fourfoldWeightFirstFourth a + fourfoldWeightSecondFourth a + fourfoldWeightThirdFourth a + fourfoldWeightFourthFifth a) := by ring
          _ = 0 := by rw [e13, g13]; ring,
     by calc (P.coeff d04 - lam * fourfoldWeightFirstFifth a) + (P.coeff d14 - lam * fourfoldWeightSecondFifth a) + (P.coeff d24 - lam * fourfoldWeightThirdFifth a) + (P.coeff d34 - lam * fourfoldWeightFourthFifth a)
            = (P.coeff d04 + P.coeff d14 + P.coeff d24 + P.coeff d34) - lam * (fourfoldWeightFirstFifth a + fourfoldWeightSecondFifth a + fourfoldWeightThirdFifth a + fourfoldWeightFourthFifth a) := by ring
          _ = 0 := by rw [e14, g14]; ring⟩
    ⟨by calc (P.coeff d01 - lam * fourfoldWeightFirstSecond a) * a 1 + (P.coeff d02 - lam * fourfoldWeightFirstThird a) * a 2 + (P.coeff d03 - lam * fourfoldWeightFirstFourth a) * a 3 + (P.coeff d04 - lam * fourfoldWeightFirstFifth a) * a 4
            = (P.coeff d01 * a 1 + P.coeff d02 * a 2 + P.coeff d03 * a 3 + P.coeff d04 * a 4) - lam * (fourfoldWeightFirstSecond a * a 1 + fourfoldWeightFirstThird a * a 2 + fourfoldWeightFirstFourth a * a 3 + fourfoldWeightFirstFifth a * a 4) := by ring
          _ = 0 := by rw [ea0, ga0]; ring,
     by calc (P.coeff d01 - lam * fourfoldWeightFirstSecond a) * a 0 + (P.coeff d12 - lam * fourfoldWeightSecondThird a) * a 2 + (P.coeff d13 - lam * fourfoldWeightSecondFourth a) * a 3 + (P.coeff d14 - lam * fourfoldWeightSecondFifth a) * a 4
            = (P.coeff d01 * a 0 + P.coeff d12 * a 2 + P.coeff d13 * a 3 + P.coeff d14 * a 4) - lam * (fourfoldWeightFirstSecond a * a 0 + fourfoldWeightSecondThird a * a 2 + fourfoldWeightSecondFourth a * a 3 + fourfoldWeightSecondFifth a * a 4) := by ring
          _ = 0 := by rw [ea1, ga1]; ring,
     by calc (P.coeff d02 - lam * fourfoldWeightFirstThird a) * a 0 + (P.coeff d12 - lam * fourfoldWeightSecondThird a) * a 1 + (P.coeff d23 - lam * fourfoldWeightThirdFourth a) * a 3 + (P.coeff d24 - lam * fourfoldWeightThirdFifth a) * a 4
            = (P.coeff d02 * a 0 + P.coeff d12 * a 1 + P.coeff d23 * a 3 + P.coeff d24 * a 4) - lam * (fourfoldWeightFirstThird a * a 0 + fourfoldWeightSecondThird a * a 1 + fourfoldWeightThirdFourth a * a 3 + fourfoldWeightThirdFifth a * a 4) := by ring
          _ = 0 := by rw [ea2, ga2]; ring,
     by calc (P.coeff d03 - lam * fourfoldWeightFirstFourth a) * a 0 + (P.coeff d13 - lam * fourfoldWeightSecondFourth a) * a 1 + (P.coeff d23 - lam * fourfoldWeightThirdFourth a) * a 2 + (P.coeff d34 - lam * fourfoldWeightFourthFifth a) * a 4
            = (P.coeff d03 * a 0 + P.coeff d13 * a 1 + P.coeff d23 * a 2 + P.coeff d34 * a 4) - lam * (fourfoldWeightFirstFourth a * a 0 + fourfoldWeightSecondFourth a * a 1 + fourfoldWeightThirdFourth a * a 2 + fourfoldWeightFourthFifth a * a 4) := by ring
          _ = 0 := by rw [ea3, ga3]; ring,
     by calc (P.coeff d04 - lam * fourfoldWeightFirstFifth a) * a 0 + (P.coeff d14 - lam * fourfoldWeightSecondFifth a) * a 1 + (P.coeff d24 - lam * fourfoldWeightThirdFifth a) * a 2 + (P.coeff d34 - lam * fourfoldWeightFourthFifth a) * a 3
            = (P.coeff d04 * a 0 + P.coeff d14 * a 1 + P.coeff d24 * a 2 + P.coeff d34 * a 3) - lam * (fourfoldWeightFirstFifth a * a 0 + fourfoldWeightSecondFifth a * a 1 + fourfoldWeightThirdFifth a * a 2 + fourfoldWeightFourthFifth a * a 3) := by ring
          _ = 0 := by rw [ea4, ga4]; ring⟩
  rcases hzeros with ⟨h02, h03, h04, h12, h13, h14, h23, h24, h34⟩
  change P = lam • fourfoldCremonaGenerator a
  rw [hP_dec, sub_eq_zero.mp hm01', sub_eq_zero.mp h02, sub_eq_zero.mp h03, sub_eq_zero.mp h04,
      sub_eq_zero.mp h12, sub_eq_zero.mp h13, sub_eq_zero.mp h14,
      sub_eq_zero.mp h23, sub_eq_zero.mp h24, sub_eq_zero.mp h34]
  unfold fourfoldCremonaGenerator squarefreeCubicFive
  rw [smul_eq_C_mul]
  simp only [C_mul]
  ring

/-- `PG(4, F: ` Cubic Hasse-Jet-2 Dimension Cap):
Over every field `F` with `(2 : F) ≠ 0`, every projective `m`-arc (`m ≥ 7`) in `PG(4, F)` satisfies
`Module.finrank F (CubicHasseJetNullspace v) ≤ 1`. -/
theorem cubicHasseJet_fourfold_finrank_le_one {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {m : ℕ} (hm : 7 ≤ m) {v : Fin m → Fin 5 → F} (hv : IsProjectiveArc v) :
    Module.finrank F (CubicHasseJetNullspace v) ≤ 1 := by
  rcases exists_simplexFrameArc (by omega : 6 ≤ m) hv with ⟨g, c, hw⟩
  rw [← cubicHasseJetNullspace_finrank_projTransform g c v]
  set w := projTransform g c v
  let d01 : Fin 5 →₀ ℕ := Finsupp.single 2 1 + Finsupp.single 3 1 + Finsupp.single 4 1
  let φ : CubicHasseJetNullspace w →ₗ[F] F :=
    { toFun := fun P => P.1.coeff d01
      map_add' := fun P Q => coeff_add_apply P.1 Q.1 d01
      map_smul' := fun r P => by simp }
  have hφ_inj : Function.Injective φ := by
    intro P Q hPQ
    have hsub : (P - Q).1.coeff d01 = 0 := by
      have : φ (P - Q) = 0 := by rw [map_sub, hPQ, sub_self]
      exact this
    have hsmul := fourfold_simplex_mem_eq_smul_cremonaGenerator h2 hm hw (P - Q).2
    dsimp only at hsmul
    rw [hsub, zero_mul, zero_smul] at hsmul
    exact sub_eq_zero.mp (Subtype.ext hsmul)
  have hle := LinearMap.finrank_le_finrank_of_injective hφ_inj
  simpa [Module.finrank_self] using hle

/-- `PG(4, F: ` Biconditional Cubic Hasse-Jet-2 NRC Rigidity):
Over every field `F` with `(2 : F) ≠ 0` (including characteristic `3`), for every `m ≥ 8` and
every projective `m`-arc `v : Fin m → Fin 5 → F`:
`CubicHasseJetNullspace v ≠ ⊥ ↔ LiesOnProjectiveNRC v`, and equivalently
`1 ≤ Module.finrank F (CubicHasseJetNullspace v) ↔ LiesOnProjectiveNRC v` and
`Module.finrank F (CubicHasseJetNullspace v) = 1 ↔ LiesOnProjectiveNRC v`. -/
theorem cubicHasseJet_fourfold_ne_bot_iff_nrc {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {m : ℕ} (hm : 8 ≤ m) {v : Fin m → Fin 5 → F} (hv : IsProjectiveArc v) :
    CubicHasseJetNullspace v ≠ ⊥ ↔ LiesOnProjectiveNRC v := by
  constructor
  · intro hne
    rcases exists_simplexFrameArc (by omega : 6 ≤ m) hv with ⟨g, c, hw⟩
    rw [← liesOnProjectiveNRC_iff_projTransform g c v]
    set w := projTransform g c v
    have hw_ne : CubicHasseJetNullspace w ≠ ⊥ := by
      intro hbot
      apply hne
      rw [eq_bot_iff]
      intro P hP
      rw [Submodule.mem_bot]
      let e := (cubicHasseJetEquiv g c v).symm
      have hmem : (e ⟨P, hP⟩).1 ∈ (⊥ : Submodule F _) := hbot ▸ (e ⟨P, hP⟩).2
      have he0 : e ⟨P, hP⟩ = 0 := Subtype.ext (Submodule.mem_bot F |>.mp hmem)
      simpa [e] using congrArg Subtype.val (congrArg (cubicHasseJetEquiv g c v) he0)
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hw_ne with ⟨P, hP, hP_nz⟩
    let a : Fin 5 → F := fun j => (w ⟨6, by omega⟩ j)⁻¹
    have ha : ∀ i j : Fin 5, i ≠ j → a i ≠ a j := by
      intro i j hij heq
      exact hw.coord_pairwise_ne ⟨6, by omega⟩ (by show 5 + 1 ≤ 6; omega) i j hij (inv_injective heq)
    have hsmul := fourfold_simplex_mem_eq_smul_cremonaGenerator h2 (by omega) hw hP
    dsimp only at hsmul
    let lam := P.coeff (Finsupp.single 2 1 + Finsupp.single 3 1 + Finsupp.single 4 1) * (fourfoldWeightFirstSecond a)⁻¹
    have hlam_nz : lam ≠ 0 := by
      intro h0; apply hP_nz; rw [hsmul]; change lam • fourfoldCremonaGenerator a = 0; rw [h0, zero_smul]
    have hgen_mem : fourfoldCremonaGenerator a ∈ CubicHasseJetNullspace w := by
      have : fourfoldCremonaGenerator a = lam⁻¹ • P := by
        rw [hsmul]; change fourfoldCremonaGenerator a = lam⁻¹ • (lam • fourfoldCremonaGenerator a)
        rw [smul_smul, inv_mul_cancel₀ hlam_nz, one_smul]
      rw [this]
      exact (CubicHasseJetNullspace w).smul_mem lam⁻¹ hP
    refine simplexFrame_fourfold_liesOnProjectiveNRC_of_reciprocal_span (by omega) hw.basis_pts hw.coord_ne_zero ha ?_
    intro r hr
    have hr_jet := hgen_mem.2 r
    have hr_nz := hw.coord_ne_zero r hr
    have hcrem := (squarefreeCubicFive_jet_iff_reciprocal h2 _ _ _ _ _ _ _ _ _ _ hr_nz).mp hr_jet
    exact fourfoldWeight_kernel_eq_span h2 ha hcrem
  · rintro ⟨g₀, c₀, s, t, _, hv_eq⟩
    have hv_tr : v = projTransform g₀ c₀ (fun i => normalRationalHomPoint 5 (s i) (t i)) := funext hv_eq
    rw [hv_tr]
    intro hbot
    let v_std : Fin m → Fin 5 → F := fun i => normalRationalHomPoint 5 (s i) (t i)
    let M : MvPolynomial (Fin 5) F := catalecticantCubicMinor 0 1 2 (by omega) (by omega) (by omega)
    have hM_hom : M.IsHomogeneous 3 := by
      have hX : ∀ u : Fin 5, (X u : MvPolynomial (Fin 5) F).IsHomogeneous 1 := isHomogeneous_X F
      have hterm : ∀ u₁ u₂ u₃ : Fin 5,
          (X u₁ * X u₂ * X u₃ : MvPolynomial (Fin 5) F).IsHomogeneous 3 :=
        fun u₁ u₂ u₃ => ((hX u₁).mul (hX u₂)).mul (hX u₃)
      have heqM : M = X 0 * X 2 * X 4 - X 0 * X 3 * X 3 - X 1 * X 1 * X 4 +
                      X 1 * X 3 * X 2 + X 2 * X 1 * X 3 - X 2 * X 2 * X 2 := by
        dsimp [M, catalecticantCubicMinor]; ring
      rw [heqM, ← mem_homogeneousSubmodule]
      repeat first | apply Submodule.sub_mem | apply Submodule.add_mem
      all_goals { rw [mem_homogeneousSubmodule]; exact hterm _ _ _ }
    have hM_mem : M ∈ CubicHasseJetNullspace v_std := by
      refine ⟨(mem_homogeneousSubmodule 3 M).mpr hM_hom, fun i => ⟨?_, fun j => ?_⟩⟩
      · exact catalecticantCubicMinor_eval_normalRational_eq_zero 0 1 2 (by omega) (by omega) (by omega) (s i) (t i)
      · exact pderiv_catalecticantCubicMinor_eval_normalRational_eq_zero 0 1 2 (by omega) (by omega) (by omega) j (s i) (t i)
    have hM_nz : M ≠ 0 := by
      intro h0
      let pt5 : Fin 5 → F := ![0, 0, -1, 0, 0]
      have hev1 : eval pt5 M = 1 := by
        have heqM : M = X 0 * X 2 * X 4 - X 0 * X 3 * X 3 - X 1 * X 1 * X 4 +
                        X 1 * X 3 * X 2 + X 2 * X 1 * X 3 - X 2 * X 2 * X 2 := by
          dsimp [M, catalecticantCubicMinor]; ring
        rw [heqM]
        simp [pt5]
      rw [h0, map_zero] at hev1
      exact one_ne_zero hev1.symm
    let Q := (cubicHasseJetEquiv g₀ c₀ v_std).symm ⟨M, hM_mem⟩
    have hQ0 : Q.1 = 0 := by
      have hmem : Q.1 ∈ (⊥ : Submodule F _) := hbot ▸ Q.2
      exact (Submodule.mem_bot F).mp hmem
    have hMQ : (⟨M, hM_mem⟩ : CubicHasseJetNullspace v_std) = 0 := by
      have := congrArg (cubicHasseJetEquiv g₀ c₀ v_std) (Subtype.ext hQ0 : Q = 0)
      simpa [Q] using this
    exact hM_nz (congrArg Subtype.val hMQ)

private lemma finrank_eq_zero_of_subsingleton_inst {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Subsingleton V] :
    Module.finrank K V = 0 :=
  Module.finrank_zero_of_subsingleton

theorem cubicHasseJet_fourfold_nrc_rigidity_iff {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {m : ℕ} (hm : 8 ≤ m) {v : Fin m → Fin 5 → F} (hv : IsProjectiveArc v) :
    1 ≤ Module.finrank F (CubicHasseJetNullspace v) ↔ LiesOnProjectiveNRC v := by
  rw [← cubicHasseJet_fourfold_ne_bot_iff_nrc h2 hm hv]
  constructor
  · intro hge1 hbot
    have hsub : Subsingleton (CubicHasseJetNullspace v) :=
      ⟨fun a b => Subtype.ext (by
        have ha : a.1 ∈ (⊥ : Submodule F _) := hbot ▸ a.2
        have hb : b.1 ∈ (⊥ : Submodule F _) := hbot ▸ b.2
        rw [(Submodule.mem_bot F).mp ha, (Submodule.mem_bot F).mp hb])⟩
    have h0 : Module.finrank F (CubicHasseJetNullspace v) = 0 :=
      @finrank_eq_zero_of_subsingleton_inst F (CubicHasseJetNullspace v) _ _ _ hsub
    omega
  · intro hne
    rcases exists_simplexFrameArc (by omega : 6 ≤ m) hv with ⟨g, c, hw⟩
    rw [← cubicHasseJetNullspace_finrank_projTransform g c v]
    set w := projTransform g c v
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hne with ⟨Pv, hPv, hPv_nz⟩
    let Qw := (cubicHasseJetEquiv g c v).symm ⟨Pv, hPv⟩
    have hQw_nz : Qw ≠ 0 := by
      intro h0
      have := congrArg (cubicHasseJetEquiv g c v) h0
      simp only [Qw, LinearEquiv.apply_symm_apply, map_zero] at this
      exact hPv_nz (congrArg Subtype.val this)
    let d01 : Fin 5 →₀ ℕ := Finsupp.single 2 1 + Finsupp.single 3 1 + Finsupp.single 4 1
    let φ : CubicHasseJetNullspace w →ₗ[F] F :=
      { toFun := fun P => P.1.coeff d01
        map_add' := fun P Q => coeff_add_apply P.1 Q.1 d01
        map_smul' := fun r P => by simp }
    have hφ_inj : Function.Injective φ := by
      intro P Q hPQ
      have hsub : (P - Q).1.coeff d01 = 0 := by
        have : φ (P - Q) = 0 := by rw [map_sub, hPQ, sub_self]
        exact this
      have hsmul := fourfold_simplex_mem_eq_smul_cremonaGenerator h2 (by omega) hw (P - Q).2
      dsimp only at hsmul
      rw [hsub, zero_mul, zero_smul] at hsmul
      exact sub_eq_zero.mp (Subtype.ext hsmul)
    have hφQ_nz : φ Qw ≠ 0 := fun h0 => hQw_nz (hφ_inj (h0.trans (map_zero φ).symm))
    have hφ_surj : Function.Surjective φ := fun y =>
      ⟨(y * (φ Qw)⁻¹) • Qw, by simp [mul_assoc, inv_mul_cancel₀ hφQ_nz]⟩
    have h1 : Module.finrank F (CubicHasseJetNullspace w) = 1 :=
      (LinearEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).finrank_eq.trans (Module.finrank_self F)
    omega

theorem cubicHasseJet_fourfold_finrank_eq_one_iff {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {m : ℕ} (hm : 8 ≤ m) {v : Fin m → Fin 5 → F} (hv : IsProjectiveArc v) :
    Module.finrank F (CubicHasseJetNullspace v) = 1 ↔ LiesOnProjectiveNRC v := by
  have hle := cubicHasseJet_fourfold_finrank_le_one h2 (by omega) hv
  rw [← cubicHasseJet_fourfold_nrc_rigidity_iff h2 hm hv]
  omega

end TruthMines.CatalecticantCubicArcRigidity
