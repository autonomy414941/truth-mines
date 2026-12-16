import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Matrix.Basic
import TruthMines.LonelyRunnerMixedThresholds.ShiftedDefs

set_option autoImplicit false

/-!
# Zonotopal Covering-Radius Formulation and 2D Shift-Invariance for `SMLPS_k`

Adapts the lattice-zonotope covering-radius formulation of the Shifted Lonely Runner Conjecture
(Matthias Henze and Romanos Diogenes Malikiosis, *Adv. Geom.* 17(3), 2017, 267–276; David Alcántara,
Francisco Criado, and Francisco Santos, `arXiv:2506.13379v1`, June 2025, Section 2) to mixed
thresholds, directly answering Section 5, Open Question 5 of Alathea Jensen, *Mixed thresholds in
the Lonely Runner Conjecture*, `arXiv:2605.27941v1` (May 2026), p. 21:

* **`exists_unimodularKernelProj_of_gcd_eq_one`**: Every primitive `(n + 1)`-tuple of nonnegative
  integers `s` (`gcd(s_0, …, s_n) = 1`) admits an explicit unimodular integer projection matrix
  `U ∈ ℤ^{n × (n + 1)}` with `U : ℤ^{n+1} ↠ ℤ^n`, `ker_ℝ U = ℝ s`, and `ker_ℤ U = ℤ s`.
* **`holdsShiftedMixedLRCOn_iff_mixedZonotope_covers_torus`**: For any valid mixed threshold vector
  `d ∈ (0, 1 / 2]^{n+1}` and unimodular kernel projection `U` for `s`, shifted mixed loneliness holds
  on `s` at `d` if and only if the projected mixed `n`-zonotope
  `Z(U, d) = {∑_{i=0}^n x_i u_i : |x_i| ≤ (1 - 2 d_i) / 2}` covers `ℝ^n / ℤ^n`.
* **`smlps_lt_half`**: For every `k ≥ 2`, `SMLPS_k ⊆ (0, 1 / 2)^k`.
* **`smlps_two_eq` and `smlps_two_eq_mlps_two`**: Exact 2D characterization and shift-invariance
  `SMLPS_2 = MLPS_2 = {d ∈ (0, 1 / 2]^2 : 2 d_0 + d_1 ≤ 1 ∧ d_0 + 2 d_1 ≤ 1}`.
-/

namespace TruthMines.LonelyRunnerMixedThresholds

open scoped BigOperators
open Set TruthMines.LonelyRunnerSpectralGap

/-! ### Unimodular kernel projections and mixed Lonely Runner zonotopes -/

/-- An integer `n × (n + 1)` matrix `U` is a **unimodular kernel projection** for an `(n + 1)`-tuple
of speeds `s` if `U s = 0`, `U : ℤ^{n+1} → ℤ^n` is surjective, `ker_ℝ U = ℝ s`, and
`ker_ℤ U = ℤ s`. The columns of `U` are the `n + 1` lattice generators of the Lonely Runner
`n`-zonotope associated to `s` (Alcántara–Criado–Santos, `arXiv:2506.13379v1`, Section 2.1). -/
structure IsUnimodularKernelProj {n : ℕ} (U : Matrix (Fin n) (Fin (n + 1)) ℤ)
    (s : Fin (n + 1) → ℕ) : Prop where
  ker_speed : ∀ r : Fin n, ∑ i : Fin (n + 1), U r i * (s i : ℤ) = 0
  surj_int : ∀ z : Fin n → ℤ, ∃ w : Fin (n + 1) → ℤ,
    ∀ r : Fin n, ∑ i : Fin (n + 1), U r i * w i = z r
  ker_real : ∀ v : Fin (n + 1) → ℝ,
    (∀ r : Fin n, ∑ i : Fin (n + 1), (U r i : ℝ) * v i = 0) →
    ∃ t : ℝ, ∀ i : Fin (n + 1), v i = (s i : ℝ) * t
  ker_int : ∀ w : Fin (n + 1) → ℤ,
    (∀ r : Fin n, ∑ i : Fin (n + 1), U r i * w i = 0) →
    ∃ c : ℤ, ∀ i : Fin (n + 1), w i = c * (s i : ℤ)

/-- **Projected mixed Lonely Runner `n`-zonotope `Z(U, d)`**: the centrally symmetric projection
into `ℝ^n` of the mixed safe orthotope `∏_{i=0}^n [-(1 - 2 d_i) / 2, (1 - 2 d_i) / 2]` under `U`. -/
def mixedZonotope {n : ℕ} (U : Matrix (Fin n) (Fin (n + 1)) ℤ)
    (d : Fin (n + 1) → ℝ) : Set (Fin n → ℝ) :=
  {y | ∃ x : Fin (n + 1) → ℝ,
    (∀ i : Fin (n + 1), |x i| ≤ (1 - 2 * d i) / 2) ∧
    ∀ r : Fin n, y r = ∑ i : Fin (n + 1), (U r i : ℝ) * x i}

/-- **`Z(U, d)` covers the `n`-torus `ℝ^n / ℤ^n`** (equivalently, `Z(U, d) + ℤ^n = ℝ^n`, or the
lattice covering radius of `Z(U, d)` with respect to `ℤ^n` is at most `1`). -/
def mixedZonotopeCoversTorus {n : ℕ} (U : Matrix (Fin n) (Fin (n + 1)) ℤ)
    (d : Fin (n + 1) → ℝ) : Prop :=
  ∀ y : Fin n → ℝ, ∃ z : Fin n → ℤ,
    (fun r => y r - (z r : ℝ)) ∈ mixedZonotope U d

/-! ### Iterated Bézout identity and existence of unimodular kernel projections -/

private lemma gcd_univ_fin_succ {n : ℕ} (s : Fin (n + 2) → ℕ) :
    (Finset.univ : Finset (Fin (n + 2))).gcd s =
      Nat.gcd (s (Fin.last (n + 1)))
        ((Finset.univ : Finset (Fin (n + 1))).gcd (fun j => s j.castSucc)) := by
  have huniv : (Finset.univ : Finset (Fin (n + 2))) =
      insert (Fin.last (n + 1)) ((Finset.univ : Finset (Fin (n + 1))).image Fin.castSucc) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_iff]
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · exact Or.inr ⟨j, trivial, rfl⟩
    · exact Or.inl rfl
  rw [huniv, Finset.gcd_insert, Finset.gcd_image]
  rfl

private lemma exists_int_comb_eq_fin_gcd :
    ∀ (n : ℕ) (s : Fin (n + 1) → ℕ),
      ∃ p : Fin (n + 1) → ℤ,
        ∑ i : Fin (n + 1), p i * (s i : ℤ) =
          (((Finset.univ : Finset (Fin (n + 1))).gcd s : ℕ) : ℤ)
  | 0, s => by
      refine ⟨fun _ => 1, ?_⟩
      have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by ext i; fin_cases i; simp
      rw [huniv]
      simp
  | n + 1, s => by
      let sInit : Fin (n + 1) → ℕ := fun j => s j.castSucc
      let gInit : ℕ := (Finset.univ : Finset (Fin (n + 1))).gcd sInit
      let sLast : ℕ := s (Fin.last (n + 1))
      rcases exists_int_comb_eq_fin_gcd n sInit with ⟨pInit, hpInit⟩
      let a : ℤ := Nat.gcdA sLast gInit
      let b : ℤ := Nat.gcdB sLast gInit
      have hbez : ((Nat.gcd sLast gInit : ℕ) : ℤ) = (sLast : ℤ) * a + (gInit : ℤ) * b :=
        Nat.gcd_eq_gcd_ab sLast gInit
      let p : Fin (n + 2) → ℤ := Fin.snoc (fun j => b * pInit j) a
      refine ⟨p, ?_⟩
      rw [gcd_univ_fin_succ, Fin.sum_univ_castSucc]
      simp only [p, Fin.snoc_castSucc, Fin.snoc_last]
      have hsum : ∑ i : Fin (n + 1), b * pInit i * (s i.castSucc : ℤ) =
          b * ∑ i : Fin (n + 1), pInit i * (sInit i : ℤ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        dsimp [sInit]
        ring
      rw [hsum, hpInit]
      dsimp [gInit, sLast] at hbez ⊢
      linarith

/-- Every primitive `(n + 1)`-tuple of nonnegative integers `s` (`gcd(s_0, …, s_n) = 1`) admits a
unimodular integer projection matrix `U : Matrix (Fin n) (Fin (n + 1)) ℤ`. -/
theorem exists_unimodularKernelProj_of_gcd_eq_one :
    ∀ {n : ℕ} {s : Fin (n + 1) → ℕ},
      (Finset.univ : Finset (Fin (n + 1))).gcd s = 1 →
      ∃ U : Matrix (Fin n) (Fin (n + 1)) ℤ, IsUnimodularKernelProj U s
  | 0, s, hprim => by
      have hs0 : s 0 = 1 := by
        have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by ext i; fin_cases i; simp
        rw [huniv] at hprim
        simpa using hprim
      refine ⟨fun r => Fin.elim0 r, ?_⟩
      refine ⟨fun r => Fin.elim0 r,
        fun z => ⟨fun _ => 0, fun r => Fin.elim0 r⟩,
        fun v _ => ⟨v 0, fun i => by fin_cases i; simp [hs0]⟩,
        fun w _ => ⟨w 0, fun i => by fin_cases i; simp [hs0]⟩⟩
  | n + 1, s, hprim => by
      let sInit : Fin (n + 1) → ℕ := fun j => s j.castSucc
      let g : ℕ := (Finset.univ : Finset (Fin (n + 1))).gcd sInit
      let sLast : ℕ := s (Fin.last (n + 1))
      have hgcd_pair : Nat.gcd sLast g = 1 := by
        rw [← gcd_univ_fin_succ]
        exact hprim
      by_cases hg0 : g = 0
      · have hsInit0 : ∀ j : Fin (n + 1), s j.castSucc = 0 := by
          intro j
          have hdvd : g ∣ sInit j := Finset.gcd_dvd (Finset.mem_univ j)
          rw [hg0] at hdvd
          exact zero_dvd_iff.mp hdvd
        have hsLast1 : sLast = 1 := by
          rw [hg0, Nat.gcd_zero_right] at hgcd_pair
          exact hgcd_pair

        let U0 : Matrix (Fin (n + 1)) (Fin (n + 2)) ℤ := fun r =>
          Fin.snoc (fun j : Fin (n + 1) => if r = j then (1 : ℤ) else 0) 0
        refine ⟨U0, ?_⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro r
          rw [Fin.sum_univ_castSucc]
          simp [U0, hsInit0]
        · intro z
          refine ⟨Fin.snoc z 0, fun r => ?_⟩
          rw [Fin.sum_univ_castSucc]
          simp [U0]
        · intro v hv
          refine ⟨v (Fin.last (n + 1)), fun i => ?_⟩
          rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
          · have hj := hv j
            rw [Fin.sum_univ_castSucc] at hj
            simp [U0] at hj
            rw [hj, hsInit0 j]
            simp
          · dsimp [sLast] at hsLast1
            rw [hsLast1]
            simp
        · intro w hw
          refine ⟨w (Fin.last (n + 1)), fun i => ?_⟩
          rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
          · have hj := hw j
            rw [Fin.sum_univ_castSucc] at hj
            simp [U0] at hj
            rw [hj, hsInit0 j]
            simp
          · dsimp [sLast] at hsLast1
            rw [hsLast1]
            simp
      · have hg_pos : 0 < g := Nat.pos_of_ne_zero hg0
        let s' : Fin (n + 1) → ℕ := fun j => sInit j / g
        have hs'_mul : ∀ j : Fin (n + 1), g * s' j = s j.castSucc := fun j =>
          Nat.mul_div_cancel' (Finset.gcd_dvd (Finset.mem_univ j))
        have hs'_prim : (Finset.univ : Finset (Fin (n + 1))).gcd s' = 1 := by
          let d' : ℕ := (Finset.univ : Finset (Fin (n + 1))).gcd s'
          have hdvd_g : g * d' ∣ g := by
            refine Finset.dvd_gcd fun j _ => ?_
            have hd' : d' ∣ s' j := Finset.gcd_dvd (Finset.mem_univ j)
            rcases hd' with ⟨q, hq⟩
            refine ⟨q, ?_⟩
            dsimp [sInit]
            rw [← hs'_mul j, hq]
            ring
          rcases hdvd_g with ⟨q, hq⟩
          have h1 : d' * q = 1 := by
            have : g * (d' * q) = g * 1 := by linarith
            exact Nat.eq_of_mul_eq_mul_left hg_pos this
          exact Nat.eq_one_of_mul_eq_one_right h1
        rcases exists_unimodularKernelProj_of_gcd_eq_one hs'_prim with ⟨U', hU'⟩
        rcases exists_int_comb_eq_fin_gcd n s' with ⟨p, hp⟩
        rw [hs'_prim, Nat.cast_one] at hp
        let aBez : ℤ := Nat.gcdA sLast g
        let bBez : ℤ := Nat.gcdB sLast g
        have hbez : (sLast : ℤ) * aBez + (g : ℤ) * bBez = 1 := by
          have h := Nat.gcd_eq_gcd_ab sLast g
          rw [hgcd_pair, Nat.cast_one] at h
          exact h.symm
        let U : Matrix (Fin (n + 1)) (Fin (n + 2)) ℤ :=
          Fin.snoc
            (fun r : Fin n => Fin.snoc (fun j : Fin (n + 1) => U' r j) 0)
            (Fin.snoc (fun j : Fin (n + 1) => (sLast : ℤ) * p j) (-(g : ℤ)))
        have hp_real : ∑ j : Fin (n + 1), (p j : ℝ) * (s' j : ℝ) = 1 := by
          exact_mod_cast hp
        refine ⟨U, ?_⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro r
          rcases Fin.eq_castSucc_or_eq_last r with ⟨r0, rfl⟩ | rfl
          · rw [Fin.sum_univ_castSucc]
            simp only [U, Fin.snoc_castSucc, Fin.snoc_last, zero_mul, add_zero]
            have hfactor : ∑ j : Fin (n + 1), U' r0 j * (s j.castSucc : ℤ) =
                (g : ℤ) * ∑ j : Fin (n + 1), U' r0 j * (s' j : ℤ) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro j _
              rw [← hs'_mul j]
              push_cast
              ring
            rw [hfactor, hU'.ker_speed r0, mul_zero]
          · rw [Fin.sum_univ_castSucc]
            simp only [U, Fin.snoc_last, Fin.snoc_castSucc]
            have hfactor : ∑ j : Fin (n + 1), (sLast : ℤ) * p j * (s j.castSucc : ℤ) =
                (sLast : ℤ) * (g : ℤ) * ∑ j : Fin (n + 1), p j * (s' j : ℤ) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro j _
              rw [← hs'_mul j]
              push_cast
              ring
            rw [hfactor, hp]
            dsimp [sLast]
            ring
        · intro z
          rcases hU'.surj_int (fun r0 : Fin n => z r0.castSucc) with ⟨w', hw'⟩
          let rem : ℤ := z (Fin.last n) - ∑ j : Fin (n + 1), (sLast : ℤ) * p j * w' j
          let k : ℤ := rem * aBez
          let m : ℤ := -rem * bBez
          let w : Fin (n + 2) → ℤ :=
            Fin.snoc (fun j : Fin (n + 1) => w' j + k * (s' j : ℤ)) m
          refine ⟨w, fun r => ?_⟩
          rcases Fin.eq_castSucc_or_eq_last r with ⟨r0, rfl⟩ | rfl
          · rw [Fin.sum_univ_castSucc]
            simp only [U, w, Fin.snoc_castSucc, Fin.snoc_last, zero_mul, add_zero]
            have hsplit : ∑ j : Fin (n + 1), U' r0 j * (w' j + k * (s' j : ℤ)) =
                (∑ j : Fin (n + 1), U' r0 j * w' j) +
                  k * ∑ j : Fin (n + 1), U' r0 j * (s' j : ℤ) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl
              intro j _
              ring
            rw [hsplit, hw' r0, hU'.ker_speed r0, mul_zero, add_zero]
          · rw [Fin.sum_univ_castSucc]
            simp only [U, w, Fin.snoc_last, Fin.snoc_castSucc]
            have hsplit : ∑ j : Fin (n + 1), (sLast : ℤ) * p j * (w' j + k * (s' j : ℤ)) =
                (∑ j : Fin (n + 1), (sLast : ℤ) * p j * w' j) +
                  (sLast : ℤ) * k * ∑ j : Fin (n + 1), p j * (s' j : ℤ) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl
              intro j _
              ring
            rw [hsplit, hp, mul_one]
            have hkm : (sLast : ℤ) * k + -(g : ℤ) * m = rem := by
              dsimp [k, m]
              calc
                (sLast : ℤ) * (rem * aBez) + -(g : ℤ) * (-rem * bBez)
                    = rem * ((sLast : ℤ) * aBez + (g : ℤ) * bBez) := by ring
                _ = rem * 1 := by rw [hbez]
                _ = rem := mul_one rem
            dsimp [rem] at hkm
            linarith
        · intro v hv
          have hv_top : ∀ r0 : Fin n,
              ∑ j : Fin (n + 1), (U' r0 j : ℝ) * v j.castSucc = 0 := by
            intro r0
            have h0 := hv r0.castSucc
            rw [Fin.sum_univ_castSucc] at h0
            simpa [U] using h0
          rcases hU'.ker_real (fun j => v j.castSucc) hv_top with ⟨τ, hτ⟩
          have hg_r : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
          let t : ℝ := τ / (g : ℝ)
          refine ⟨t, fun i => ?_⟩
          rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
          · rw [hτ j, ← hs'_mul j]
            dsimp [t]
            push_cast
            field_simp [hg_r.ne']
          · have hbot := hv (Fin.last n)
            rw [Fin.sum_univ_castSucc] at hbot
            simp only [U, Fin.snoc_last, Fin.snoc_castSucc, Int.cast_mul, Int.cast_natCast,
              Int.cast_neg] at hbot
            have hsum_τ : ∑ j : Fin (n + 1), (sLast : ℝ) * (p j : ℝ) * v j.castSucc =
                (sLast : ℝ) * τ * ∑ j : Fin (n + 1), (p j : ℝ) * (s' j : ℝ) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro j _
              rw [hτ j]
              ring
            rw [hsum_τ, hp_real, mul_one] at hbot
            have hv_last : (g : ℝ) * v (Fin.last (n + 1)) = (sLast : ℝ) * τ := by linarith
            dsimp [t, sLast] at hv_last ⊢
            apply mul_left_cancel₀ hg_r.ne'
            rw [hv_last]
            field_simp [hg_r.ne']
        · intro w hw
          rcases exists_int_comb_eq_fin_gcd (n + 1) s with ⟨q, hq⟩
          rw [hprim, Nat.cast_one] at hq
          have hw_real : ∀ r : Fin (n + 1),
              ∑ i : Fin (n + 2), (U r i : ℝ) * (w i : ℝ) = 0 := by
            intro r
            exact_mod_cast hw r
          -- Reuse the real-kernel proof just established above by duplicating the 12-line deduction:
          have hw_top : ∀ r0 : Fin n,
              ∑ j : Fin (n + 1), (U' r0 j : ℝ) * (w j.castSucc : ℝ) = 0 := by
            intro r0
            have h0 := hw_real r0.castSucc
            rw [Fin.sum_univ_castSucc] at h0
            simpa [U] using h0
          rcases hU'.ker_real (fun j => (w j.castSucc : ℝ)) hw_top with ⟨τ, hτ⟩
          have hg_r : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
          let t : ℝ := τ / (g : ℝ)
          have hwt : ∀ i : Fin (n + 2), (w i : ℝ) = (s i : ℝ) * t := by
            intro i
            rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
            · rw [hτ j, ← hs'_mul j]
              dsimp [t]; push_cast; field_simp [hg_r.ne']
            · have hbot := hw_real (Fin.last n)
              rw [Fin.sum_univ_castSucc] at hbot
              simp only [U, Fin.snoc_last, Fin.snoc_castSucc, Int.cast_mul, Int.cast_natCast,
                Int.cast_neg] at hbot
              have hsum_τ : ∑ j : Fin (n + 1), (sLast : ℝ) * (p j : ℝ) * (w j.castSucc : ℝ) =
                  (sLast : ℝ) * τ * ∑ j : Fin (n + 1), (p j : ℝ) * (s' j : ℝ) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro j _
                rw [hτ j]; ring
              rw [hsum_τ, hp_real, mul_one] at hbot
              have hv_last : (g : ℝ) * (w (Fin.last (n + 1)) : ℝ) = (sLast : ℝ) * τ := by linarith
              dsimp [t, sLast] at hv_last ⊢
              apply mul_left_cancel₀ hg_r.ne'
              rw [hv_last]
              field_simp [hg_r.ne']
          let c : ℤ := ∑ i : Fin (n + 2), q i * w i
          have htc : t = (c : ℝ) := by
            have hq_r : ∑ i : Fin (n + 2), (q i : ℝ) * (s i : ℝ) = 1 := by exact_mod_cast hq
            calc
              t = (∑ i : Fin (n + 2), (q i : ℝ) * (s i : ℝ)) * t := by rw [hq_r, one_mul]
              _ = ∑ i : Fin (n + 2), (q i : ℝ) * ((s i : ℝ) * t) := by
                    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; ring
              _ = ∑ i : Fin (n + 2), (q i : ℝ) * (w i : ℝ) := by
                    apply Finset.sum_congr rfl; intro i _; rw [hwt i]
              _ = (c : ℝ) := by dsimp [c]; push_cast; rfl
          refine ⟨c, fun i => ?_⟩
          have hi := hwt i
          rw [htc, mul_comm] at hi
          exact_mod_cast hi

/-! ### Exact zonotopal torus-covering equivalence (Jensen Question 5) -/

/-- **Zonotopal Covering Equivalence for Shifted Mixed Thresholds**
(resolving Alathea Jensen, `arXiv:2605.27941v1`, Section 5, Question 5, adapting Henze–Malikiosis
2017 and Alcántara–Criado–Santos `arXiv:2506.13379v1`, Proposition 2.4, to mixed thresholds):
For any valid threshold vector `d ∈ (0, 1 / 2]^{n+1}` and any unimodular kernel projection `U` of
a speed tuple `s`, shifted mixed loneliness holds on `s` at `d` if and only if the mixed Lonely
Runner `n`-zonotope `Z(U, d)` covers `ℝ^n / ℤ^n`. -/
theorem holdsShiftedMixedLRCOn_iff_mixedZonotope_covers_torus {n : ℕ}
    {d : Fin (n + 1) → ℝ} {s : Fin (n + 1) → ℕ} {U : Matrix (Fin n) (Fin (n + 1)) ℤ}
    (hd : IsValidThresholdVec d) (hU : IsUnimodularKernelProj U s) :
    HoldsShiftedMixedLRCOn d s ↔ mixedZonotopeCoversTorus U d := by
  classical
  constructor
  · intro hholds y
    let basisLift (c : Fin n) : Fin (n + 1) → ℤ :=
      Classical.choose (hU.surj_int (fun r => if r = c then 1 else 0))
    have hbasisLift : ∀ c r : Fin n,
        ∑ i : Fin (n + 1), U r i * basisLift c i = if r = c then 1 else 0 :=
      fun c => Classical.choose_spec (hU.surj_int (fun r => if r = c then 1 else 0))
    let β : Fin (n + 1) → ℝ := fun i => ∑ c : Fin n, (basisLift c i : ℝ) * y c
    have hUβ : ∀ r : Fin n, ∑ i : Fin (n + 1), (U r i : ℝ) * β i = y r := by
      intro r
      dsimp [β]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ c : Fin n,
          ∑ i : Fin (n + 1), (U r i : ℝ) * ((basisLift c i : ℝ) * y c) =
            (if r = c then (1 : ℝ) else 0) * y c := by
        intro c
        have h1 : ∑ i : Fin (n + 1), (U r i : ℝ) * ((basisLift c i : ℝ) * y c) =
            (∑ i : Fin (n + 1), (U r i : ℝ) * (basisLift c i : ℝ)) * y c := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _; ring
        rw [h1]
        congr 1
        have h2 := hbasisLift c r
        have h3 : (∑ i : Fin (n + 1), (U r i : ℝ) * (basisLift c i : ℝ)) =
            ((∑ i : Fin (n + 1), U r i * basisLift c i : ℤ) : ℝ) := by
          push_cast; rfl
        rw [h3, h2]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl (fun c _ => hterm c)]
      simp
    let α : Fin (n + 1) → ℝ := fun i => β i + 1 / 2
    rcases hholds α with ⟨t, ht⟩
    have hm_ex : ∀ i : Fin (n + 1),
        ∃ m : ℤ, |(((s i : ℝ) * t + α i) - (m : ℝ)) - 1 / 2| ≤ (1 - 2 * d i) / 2 :=
      fun i => (le_distInt_iff_exists_int_abs_sub_half_le (hd i).2).mp (ht i)
    let m : Fin (n + 1) → ℤ := fun i => Classical.choose (hm_ex i)
    have hm_spec : ∀ i : Fin (n + 1),
        |(((s i : ℝ) * t + α i) - (m i : ℝ)) - 1 / 2| ≤ (1 - 2 * d i) / 2 :=
      fun i => Classical.choose_spec (hm_ex i)
    let x : Fin (n + 1) → ℝ := fun i => (s i : ℝ) * t + β i - (m i : ℝ)
    let z : Fin n → ℤ := fun r => ∑ i : Fin (n + 1), U r i * m i
    refine ⟨z, x, ?_, ?_⟩
    · intro i
      have hx_eq : x i = (((s i : ℝ) * t + α i) - (m i : ℝ)) - 1 / 2 := by
        dsimp [x, α]; ring
      rw [hx_eq]
      exact hm_spec i
    · intro r
      have hUs_r : ∑ i : Fin (n + 1), (U r i : ℝ) * ((s i : ℝ) * t) = 0 := by
        have h1 : ∑ i : Fin (n + 1), (U r i : ℝ) * ((s i : ℝ) * t) =
            (∑ i : Fin (n + 1), (U r i : ℝ) * (s i : ℝ)) * t := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _; ring
        have h2 : ∑ i : Fin (n + 1), (U r i : ℝ) * (s i : ℝ) = 0 := by
          exact_mod_cast hU.ker_speed r
        rw [h1, h2, zero_mul]
      have hsplit : ∑ i : Fin (n + 1), (U r i : ℝ) * x i =
          (∑ i : Fin (n + 1), (U r i : ℝ) * ((s i : ℝ) * t)) +
            (∑ i : Fin (n + 1), (U r i : ℝ) * β i) -
            (∑ i : Fin (n + 1), (U r i : ℝ) * (m i : ℝ)) := by
        dsimp [x]
        simp_rw [mul_sub, mul_add]
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [hsplit, hUs_r, zero_add, hUβ r]
      dsimp [z]
      push_cast
      rfl
  · intro hcov α
    let β : Fin (n + 1) → ℝ := fun i => α i - 1 / 2
    let y : Fin n → ℝ := fun r => ∑ i : Fin (n + 1), (U r i : ℝ) * β i
    rcases hcov y with ⟨z, x, hx_bound, hUx⟩
    rcases hU.surj_int z with ⟨q, hUq⟩
    let v : Fin (n + 1) → ℝ := fun i => x i - β i + (q i : ℝ)
    have hUv : ∀ r : Fin n, ∑ i : Fin (n + 1), (U r i : ℝ) * v i = 0 := by
      intro r
      have hsplit : ∑ i : Fin (n + 1), (U r i : ℝ) * v i =
          (∑ i : Fin (n + 1), (U r i : ℝ) * x i) -
            (∑ i : Fin (n + 1), (U r i : ℝ) * β i) +
            (∑ i : Fin (n + 1), (U r i : ℝ) * (q i : ℝ)) := by
        dsimp [v]
        simp_rw [mul_add, mul_sub]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hUq_r : ∑ i : Fin (n + 1), (U r i : ℝ) * (q i : ℝ) = (z r : ℝ) := by
        exact_mod_cast hUq r
      rw [hsplit, ← hUx r, hUq_r]
      dsimp [y]
      ring
    rcases hU.ker_real v hUv with ⟨t', ht'⟩
    refine ⟨t', fun i => ?_⟩
    rw [le_distInt_iff_exists_int_abs_sub_half_le (hd i).2]
    refine ⟨q i, ?_⟩
    have hrew : (((s i : ℝ) * t' + α i) - (q i : ℝ)) - 1 / 2 = x i := by
      have hvi := ht' i
      dsimp [v, β] at hvi
      linarith
    rw [hrew]
    exact hx_bound i

/-! ### Exact 2D Characterization, Shift-Invariance, and Upper-Face Collapse -/

private lemma mlps_two_linear_constraints {d : Fin 2 → ℝ}
    (hd : d ∈ mixedLonelinessParamSpace 2) :
    2 * d 0 + d 1 ≤ 1 ∧ d 0 + 2 * d 1 ≤ 1 := by
  have h12 : ∀ (i0 i1 : Fin 2) (s : Fin 2 → ℕ),
      IsDistinctPosSpeeds s → s i0 = 1 → s i1 = 2 →
      2 * d i0 + d i1 ≤ 1 := by
    intro i0 i1 s hs hs0 hs1
    rcases hd.2 s hs with ⟨t, ht⟩
    have ht0 : d i0 ≤ distInt t := by
      have h0 := ht i0
      rw [hs0] at h0
      simpa using h0
    have ht1 : d i1 ≤ distInt ((2 : ℝ) * t) := by
      have h1 := ht i1
      rw [hs1] at h1
      simpa using h1
    let n : ℤ := ⌊t⌋
    let f : ℝ := Int.fract t
    have htf : t = (n : ℝ) + f := (Int.floor_add_fract t).symm
    have hf0 : d i0 ≤ f := le_trans ht0 (min_le_left _ _)
    have hf1 : f ≤ 1 - d i0 := by
      have := le_trans ht0 (min_le_right _ _)
      linarith
    have hmid : d i1 ≤ |(2 : ℝ) * t - ((2 * n + 1 : ℤ) : ℝ)| :=
      le_trans ht1 (distInt_le_abs_sub_int _ _)
    have hrew : |(2 : ℝ) * t - ((2 * n + 1 : ℤ) : ℝ)| = |2 * f - 1| := by
      push_cast; rw [htf]; ring_nf
    rw [hrew] at hmid
    rcases le_or_gt (2 * f - 1) 0 with hneg | hpos
    · rw [abs_of_nonpos hneg] at hmid; linarith
    · rw [abs_of_pos hpos] at hmid; linarith
  refine ⟨?_, ?_⟩
  · let s : Fin 2 → ℕ := ![1, 2]
    have hs : IsDistinctPosSpeeds s := by
      refine ⟨fun i => by fin_cases i <;> decide, fun i j hij => ?_⟩
      fin_cases i <;> fin_cases j <;> simp [s] at hij ⊢
    exact h12 0 1 s hs rfl rfl
  · let s : Fin 2 → ℕ := ![2, 1]
    have hs : IsDistinctPosSpeeds s := by
      refine ⟨fun i => by fin_cases i <;> decide, fun i j hij => ?_⟩
      fin_cases i <;> fin_cases j <;> simp [s] at hij ⊢
    have h := h12 1 0 s hs rfl rfl
    linarith

lemma mlps_pair_constraint {k : ℕ} {d : Fin k → ℝ}
    (hd : d ∈ mixedLonelinessParamSpace k) {i j : Fin k} (hij : i ≠ j) :
    2 * d i + d j ≤ 1 := by
  let d2 : Fin 2 → ℝ := fun m => if m.1 = 0 then d i else d j
  have hd2 : d2 ∈ mixedLonelinessParamSpace 2 := by
    refine ⟨fun m => ?_, fun s2 hs2 => ?_⟩
    · dsimp [d2]; split_ifs; exact hd.1 i; exact hd.1 j
    · let M : ℕ := s2 0 + s2 1 + 1
      let s : Fin k → ℕ := fun r =>
        if r = i then s2 0
        else if r = j then s2 1
        else M + r.1
      have hs : IsDistinctPosSpeeds s := by
        refine ⟨fun r => ?_, fun r1 r2 hr => ?_⟩
        · dsimp [s]
          split_ifs
          · exact hs2.1 0
          · exact hs2.1 1
          · dsimp [M]; omega
        · have hs01 : s2 0 ≠ s2 1 := fun h => absurd (hs2.2 h) (by decide)
          have hji : j ≠ i := hij.symm
          have hsi : s i = s2 0 := by simp [s]
          have hsj : s j = s2 1 := by simp [s, hji]
          have hs_other : ∀ r : Fin k, r ≠ i → r ≠ j → s r = M + r.1 := by
            intro r hri hrj; simp [s, hri, hrj]
          by_cases h1i : r1 = i <;> by_cases h2i : r2 = i
          · rw [h1i, h2i]
          · rw [h1i, hsi] at hr
            by_cases h2j : r2 = j
            · rw [h2j, hsj] at hr; exact absurd hr hs01
            · rw [hs_other r2 h2i h2j] at hr; dsimp [M] at hr; omega
          · rw [h2i, hsi] at hr
            by_cases h1j : r1 = j
            · rw [h1j, hsj] at hr; exact absurd hr.symm hs01
            · rw [hs_other r1 h1i h1j] at hr; dsimp [M] at hr; omega
          · by_cases h1j : r1 = j <;> by_cases h2j : r2 = j
            · rw [h1j, h2j]
            · rw [h1j, hsj, hs_other r2 h2i h2j] at hr; dsimp [M] at hr; omega
            · rw [h2j, hsj, hs_other r1 h1i h1j] at hr; dsimp [M] at hr; omega
            · rw [hs_other r1 h1i h1j, hs_other r2 h2i h2j] at hr; dsimp [M] at hr; exact Fin.ext (by omega)
      rcases hd.2 s hs with ⟨t, ht⟩
      refine ⟨t, fun m => ?_⟩
      fin_cases m
      · have hi := ht i
        simpa [d2, s] using hi
      · have hj := ht j
        simpa [d2, s, hij.symm] using hj
  have h := (mlps_two_linear_constraints hd2).1
  simpa [d2] using h

theorem mlps_lt_half {k : ℕ} (hk : 2 ≤ k) {d : Fin k → ℝ}
    (hd : d ∈ mixedLonelinessParamSpace k) (i : Fin k) :
    d i < 1 / 2 := by
  let j : Fin k := if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hij : i ≠ j := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [j] at hv
    by_cases hi0 : i.1 = 0
    · simp [hi0] at hv
    · simp [hi0] at hv
  have hpair := mlps_pair_constraint hd hij
  have hdj : 0 < d j := (hd.1 j).1
  linarith

theorem smlps_lt_half {k : ℕ} (hk : 2 ≤ k) {d : Fin k → ℝ}
    (hd : d ∈ shiftedMixedLonelinessParamSpace k) (i : Fin k) :
    d i < 1 / 2 :=
  mlps_lt_half hk (smlps_subset_mlps k hd) i

private lemma one_zonotope_length_ge_one {a b : ℕ} {d0 d1 : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b)
    (hd0 : d0 ≤ 1 / 2) (hd1 : d1 ≤ 1 / 2)
    (h21 : 2 * d0 + d1 ≤ 1) (h12 : d0 + 2 * d1 ≤ 1) :
    1 ≤ (b : ℝ) * (1 - 2 * d0) + (a : ℝ) * (1 - 2 * d1) := by
  have hlt : ∀ {p q : ℕ} {x y : ℝ},
      0 < p → p < q → x ≤ 1 / 2 → 2 * x + y ≤ 1 → x + 2 * y ≤ 1 →
      1 ≤ (q : ℝ) * (1 - 2 * x) + (p : ℝ) * (1 - 2 * y) := by
    intro p q x y hp hpq hx hxy hyx
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hpq1 : (p : ℝ) + 1 ≤ (q : ℝ) := by
      have : p + 1 ≤ q := hpq
      exact_mod_cast this
    by_cases h2p : 2 * p ≤ q
    · have h2p_r : 2 * (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast h2p
      have hcomb : 2 * (q : ℝ) * x + 2 * (p : ℝ) * y =
          2 * (p : ℝ) * (2 * x + y) + ((q : ℝ) - 2 * (p : ℝ)) * (2 * x) := by ring
      have hle1 : 2 * (p : ℝ) * (2 * x + y) ≤ 2 * (p : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hxy (by linarith)
      have hle2 : ((q : ℝ) - 2 * (p : ℝ)) * (2 * x) ≤ ((q : ℝ) - 2 * (p : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    · have hq_lt : q < 2 * p := by omega
      have hqp_r : (q : ℝ) + 1 ≤ 2 * (p : ℝ) := by
        have : q + 1 ≤ 2 * p := hq_lt
        exact_mod_cast this
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
        have : 2 ≤ p := by omega
        exact_mod_cast this
      have hq3 : (3 : ℝ) ≤ (q : ℝ) := by
        have : 3 ≤ q := by omega
        exact_mod_cast this
      have hcomb : 3 * (2 * (q : ℝ) * x + 2 * (p : ℝ) * y) =
          2 * (2 * (q : ℝ) - (p : ℝ)) * (2 * x + y) +
            2 * (2 * (p : ℝ) - (q : ℝ)) * (x + 2 * y) := by ring
      have hle1 : 2 * (2 * (q : ℝ) - (p : ℝ)) * (2 * x + y) ≤
          2 * (2 * (q : ℝ) - (p : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left hxy (by linarith)
      have hle2 : 2 * (2 * (p : ℝ) - (q : ℝ)) * (x + 2 * y) ≤
          2 * (2 * (p : ℝ) - (q : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left hyx (by linarith)
      linarith
  rcases lt_or_gt_of_ne hne with hab | hba
  · exact hlt ha hab hd0 h21 h12
  · have h := hlt hb hba hd1 (by linarith : 2 * d1 + d0 ≤ 1) (by linarith : d1 + 2 * d0 ≤ 1)
    linarith

private lemma sum_fin_two {α : Type*} [AddCommMonoid α] (f : Fin (1 + 1) → α) :
    ∑ i : Fin (1 + 1), f i = f 0 + f 1 :=
  Fin.sum_univ_two f

private lemma mem_smlps_two_of_linear_constraints {d : Fin 2 → ℝ}
    (hvalid : IsValidThresholdVec d)
    (h21 : 2 * d 0 + d 1 ≤ 1) (h12 : d 0 + 2 * d 1 ≤ 1) :
    d ∈ shiftedMixedLonelinessParamSpace 2 := by
  refine ⟨hvalid, fun s hs => ?_⟩
  let g : ℕ := Nat.gcd (s 0) (s 1)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left (s 1) (hs.1 0)
  let a : ℕ := s 0 / g
  let b : ℕ := s 1 / g
  have hsa : g * a = s 0 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hsb : g * b = s 1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have ha_pos : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h0 | hp
    · exfalso; have := hs.1 0; rw [← hsa, h0, mul_zero] at this; omega
    · exact hp
  have hb_pos : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h0 | hp
    · exfalso; have := hs.1 1; rw [← hsb, h0, mul_zero] at this; omega
    · exact hp
  have hab_ne : a ≠ b := fun h => by
    have hs_eq : s 0 = s 1 := by rw [← hsa, ← hsb, h]
    exact absurd (hs.2 hs_eq) (by decide)
  have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg_pos
  let s' : Fin (1 + 1) → ℕ := fun i => if i.1 = 0 then a else b
  have hs_eq : s = fun i => g * s' i := by
    ext i; fin_cases i
    · simp [s', hsa]
    · simp [s', hsb]
  rw [hs_eq, holdsShiftedMixedLRCOn_mul_left_iff hg_pos]
  let U : Matrix (Fin 1) (Fin (1 + 1)) ℤ :=
    fun _ i => if i.1 = 0 then (b : ℤ) else -(a : ℤ)
  have hbez : (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b = 1 := by
    have h := Nat.gcd_eq_gcd_ab a b
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    exact h.symm
  have hU : IsUnimodularKernelProj U s' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r; fin_cases r
      rw [sum_fin_two]
      dsimp [U, s']
      ring
    · intro z
      refine ⟨fun i => if i.1 = 0 then z 0 * Nat.gcdB a b else -z 0 * Nat.gcdA a b, fun r => ?_⟩
      fin_cases r
      rw [sum_fin_two]
      dsimp [U]
      calc
        (b : ℤ) * (z 0 * Nat.gcdB a b) + -(a : ℤ) * (-z 0 * Nat.gcdA a b)
            = z 0 * ((a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b) := by ring
        _ = z 0 * 1 := by rw [hbez]
        _ = z 0 := mul_one _
    · intro v hv
      have h0 := hv 0
      rw [sum_fin_two] at h0
      dsimp [U] at h0
      push_cast at h0
      have ha_r : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
      refine ⟨v 0 / (a : ℝ), fun i => ?_⟩
      fin_cases i
      · dsimp [s']
        field_simp [ha_r.ne']
      · change v 1 = (s' 1 : ℝ) * (v 0 / (a : ℝ))
        dsimp [s']
        have hv1 : (a : ℝ) * v 1 = (b : ℝ) * v 0 := by linarith
        apply mul_left_cancel₀ ha_r.ne'
        rw [hv1]
        field_simp [ha_r.ne']
    · intro w hw
      have h0 := hw 0
      rw [sum_fin_two] at h0
      dsimp [U] at h0
      let c : ℤ := w 0 * Nat.gcdA a b + w 1 * Nat.gcdB a b
      refine ⟨c, fun i => ?_⟩
      fin_cases i
      · dsimp [s', c]
        calc
          w 0 = w 0 * ((a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b) := by
                rw [hbez, mul_one]
          _ = (w 0 * Nat.gcdA a b + w 1 * Nat.gcdB a b) * (a : ℤ) +
                ((b : ℤ) * w 0 + -(a : ℤ) * w 1) * Nat.gcdB a b := by ring
          _ = (w 0 * Nat.gcdA a b + w 1 * Nat.gcdB a b) * (a : ℤ) := by
                rw [h0, zero_mul, add_zero]
      · change w 1 = c * (s' 1 : ℤ)
        dsimp [s', c]
        calc
          w 1 = w 1 * ((a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b) := by
                rw [hbez, mul_one]
          _ = (w 0 * Nat.gcdA a b + w 1 * Nat.gcdB a b) * (b : ℤ) -
                ((b : ℤ) * w 0 + -(a : ℤ) * w 1) * Nat.gcdA a b := by ring
          _ = (w 0 * Nat.gcdA a b + w 1 * Nat.gcdB a b) * (b : ℤ) := by
                rw [h0, zero_mul, sub_zero]
  rw [holdsShiftedMixedLRCOn_iff_mixedZonotope_covers_torus hvalid hU]
  intro y
  let w0 : ℝ := 1 - 2 * d 0
  let w1 : ℝ := 1 - 2 * d 1
  let L : ℝ := (b : ℝ) * w0 + (a : ℝ) * w1
  have hL_ge1 : 1 ≤ L :=
    one_zonotope_length_ge_one ha_pos hb_pos hab_ne (hvalid 0).2 (hvalid 1).2 h21 h12
  have hL_pos : 0 < L := by linarith
  let z0 : ℤ := ⌊y 0 + 1 / 2⌋
  let rem : ℝ := y 0 - (z0 : ℝ)
  have hrem_abs : |rem| ≤ 1 / 2 := by
    rw [abs_le]
    have h1 : (z0 : ℝ) ≤ y 0 + 1 / 2 := Int.floor_le _
    have h2 : y 0 + 1 / 2 < (z0 : ℝ) + 1 := Int.lt_floor_add_one _
    dsimp [rem]
    exact ⟨by linarith, by linarith⟩
  let lam : ℝ := rem / L
  have hlam_abs : |lam| ≤ 1 / 2 := by
    dsimp [lam]
    rw [abs_div, abs_of_pos hL_pos, div_le_iff₀ hL_pos]
    calc
      |rem| ≤ 1 / 2 := hrem_abs
      _ ≤ (1 / 2) * L := by linarith
  refine ⟨fun _ => z0, fun i => if i.1 = 0 then lam * w0 else -(lam * w1), ?_, ?_⟩
  · intro i
    fin_cases i
    · dsimp
      have hw0_nn : 0 ≤ w0 := by dsimp [w0]; linarith [(hvalid 0).2]
      rw [abs_mul, abs_of_nonneg hw0_nn]
      dsimp [w0] at hw0_nn ⊢
      nlinarith
    · change |-(lam * w1)| ≤ (1 - 2 * d 1) / 2
      have hw1_nn : 0 ≤ w1 := by dsimp [w1]; linarith [(hvalid 1).2]
      rw [abs_neg, abs_mul, abs_of_nonneg hw1_nn]
      dsimp [w1] at hw1_nn ⊢
      nlinarith
  · intro r
    fin_cases r
    rw [sum_fin_two]
    dsimp [U]
    push_cast
    have hsum : (b : ℝ) * (lam * w0) + -(a : ℝ) * -(lam * w1) = lam * L := by
      dsimp [L]; ring
    rw [hsum]
    dsimp [lam, rem]
    field_simp [hL_pos.ne']

/-- **Exact Polygon Formula for `SMLPS_2`**:
`SMLPS_2 = {d ∈ (0, 1 / 2]^2 : 2 d_0 + d_1 ≤ 1 ∧ d_0 + 2 d_1 ≤ 1}`. -/
theorem smlps_two_eq :
    shiftedMixedLonelinessParamSpace 2 =
      {d : Fin 2 → ℝ | IsValidThresholdVec d ∧ 2 * d 0 + d 1 ≤ 1 ∧ d 0 + 2 * d 1 ≤ 1} := by
  ext d
  constructor
  · intro hd
    exact ⟨hd.1, mlps_two_linear_constraints (smlps_subset_mlps 2 hd)⟩
  · rintro ⟨hvalid, h21, h12⟩
    exact mem_smlps_two_of_linear_constraints hvalid h21 h12

/-- **2D Shift-Invariance (`SMLPS_2 = MLPS_2`)**:
In dimension `k = 2` (two moving runners plus one stationary runner), allowing arbitrary initial
runner positions leaves the mixed loneliness parameter space completely unchanged. -/
theorem smlps_two_eq_mlps_two :
    shiftedMixedLonelinessParamSpace 2 = mixedLonelinessParamSpace 2 := by
  apply Subset.antisymm (smlps_subset_mlps 2)
  intro d hd
  rcases mlps_two_linear_constraints hd with ⟨h21, h12⟩
  exact mem_smlps_two_of_linear_constraints hd.1 h21 h12

end TruthMines.LonelyRunnerMixedThresholds
