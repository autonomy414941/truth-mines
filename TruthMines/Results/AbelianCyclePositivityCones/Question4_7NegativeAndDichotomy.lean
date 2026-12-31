module

public import TruthMines.Results.AbelianCyclePositivityCones.Question4_7Half1
public import TruthMines.Results.AbelianCyclePositivityCones.Question4_7CosetAndPositive

/-!
# Negative Regime `3 ≤ k ≤ g - 1` and Complete Dichotomy for Rempel Question 4.7

This file completes the resolution of Question 4.7 of Max Rempel
([`arXiv:1109.2483v2`, p. 26](https://arxiv.org/abs/1109.2483)):
1. **Dual codimension-`k` witness `betaStar4` (`3 ≤ k ≤ g`)**: an explicit `4`-monomial class in
   `N^k_can(A × A)` equal to the `k`-fold product of rank-`1` divisors along `(1, -1, 1, 0, …, 0)`
   with rank-`1` block `k! · (e_{k-1} - e_{k-3}) ⊗ (e_{k-1} - e_{k-3})`, hence belonging to
   `Sym^k Psef¹_can(A × A) ⊆ Semi^k_can(A × A)`.
2. **Codimension-`(2g - k)` counterexample `alphaStar` (`3 ≤ k < g`)**: an explicit `4`-monomial
   class in `N^{2g-k}_can(A × A)` whose `fMon` pairing kernel satisfies the exact Pascal-recurrence
   signed complement duality `fAlphaStar(g - k + t, n00, n11) = (-1)^{k - 2t - n00 - n11}
   fBeta4(t, n11, n00) / (k - 3)!`.
3. **Semipositivity & rank-`1` block**: signed-complement transfer from `betaStar4` proves
   `alphaStar ∈ Semi^{2g-k}_can(A × A)`, while `t = 0` evaluation proves
   `hermiteTopSymBlock alphaStar = (k! / (k - 3)!) (e_1 - e_3) ⊗ (e_1 - e_3)` of rank `1`.
4. **`{0, 1, -1}` double-site swap disproof**: every active coset permutation in any hypothetical
   `RankOneProductCone` decomposition of `alphaStar` would have single-site polynomial proportional
   to `ρ - ρ³` with three simple roots `{0, 1, -1}`, allowing a swap with a non-collinear double
   site to violate vanishing on `{0, 1, -1}`; hence `alphaStar ∉ Sym^{2g-k} Psef¹_can(A × A)`.
5. **Complete dichotomy (`question4_7_secondHalf_iff` and
   `rempelQuestion4_7_rankOneExtremalDichotomy_proof`)**.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.AbelianCyclePositivityCones

open TruthMines.Core.AlgebraicGeometry.Hodge.PositiveCycleCones

open TruthMines.Core.AlgebraicGeometry.Hodge

/-! ### 1. Dual codimension-`k` witness `betaStar4` (`3 ≤ k ≤ g`) -/

section DualBetaWitness

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]

/-- Planar vector tuple realizing `(e_{k-1} - e_{k-3})` via `polySymCoeff k`:
`![0, 1]`, `![1, -1]`, `![1, 1]`, followed by `k - 3` copies of `![1, 0]`. -/
def vBeta (k : ℕ) (r : Fin k) : Fin 2 → ℝ :=
  if r.1 = 0 then ![0, 1]
  else if r.1 = 1 then ![1, -1]
  else if r.1 = 2 then ![1, 1]
  else ![1, 0]

/-- Coefficient vector `e_{k-1} - e_{k-3}` on `Fin (k + 1)`. -/
def wBeta (k : ℕ) (i : Fin (k + 1)) : ℝ :=
  if i.1 = k - 1 then 1 else if i.1 = k - 3 then -1 else 0

theorem polySymCoeff_vBeta {k : ℕ} (hk3 : 3 ≤ k) (i : Fin (k + 1)) :
    polySymCoeff k (vBeta k) i = wBeta k i := by
  let m0 : Fin k := ⟨0, by omega⟩
  let m1 : Fin k := ⟨1, by omega⟩
  let m2 : Fin k := ⟨2, by omega⟩
  let tailSet : Finset (Fin k) := Finset.univ.filter fun m : Fin k => 3 ≤ m.1
  have htail_card : tailSet.card = k - 3 := by
    let f : Fin (k - 3) → Fin k := fun t => ⟨3 + t.1, by omega⟩
    have hf_inj : Function.Injective f := by
      intro a b h
      have hv := congrArg Fin.val h
      dsimp [f] at hv
      exact Fin.ext (by omega)
    have himg : Finset.univ.image f = tailSet := by
      ext m
      simp only [tailSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨t, rfl⟩; dsimp [f]; omega
      · intro hm
        exact ⟨⟨m.1 - 3, by have := m.2; omega⟩, Fin.ext (by dsimp [f]; omega)⟩
    rw [← himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hm0_not_tail : m0 ∉ tailSet := by simp [tailSet, m0]
  have hm1_not_tail : m1 ∉ tailSet := by simp [tailSet, m1]
  have hm2_not_tail : m2 ∉ tailSet := by simp [tailSet, m2]
  have hm01 : m0 ≠ m1 := by intro h; have := congrArg Fin.val h; dsimp [m0, m1] at this; omega
  have hm02 : m0 ≠ m2 := by intro h; have := congrArg Fin.val h; dsimp [m0, m2] at this; omega
  have hm12 : m1 ≠ m2 := by intro h; have := congrArg Fin.val h; dsimp [m1, m2] at this; omega
  let S00 : Finset (Fin k) := tailSet
  let S10 : Finset (Fin k) := insert m1 tailSet
  let S01 : Finset (Fin k) := insert m2 tailSet
  let S11 : Finset (Fin k) := insert m1 (insert m2 tailSet)
  have hcard00 : S00.card = k - 3 := htail_card
  have hcard10 : S10.card = k - 2 := by
    rw [Finset.card_insert_of_notMem hm1_not_tail, htail_card]; omega
  have hcard01 : S01.card = k - 2 := by
    rw [Finset.card_insert_of_notMem hm2_not_tail, htail_card]; omega
  have hcard11 : S11.card = k - 1 := by
    have hm1_not : m1 ∉ insert m2 tailSet := by
      simp [Finset.mem_insert, hm12, hm1_not_tail]
    rw [Finset.card_insert_of_notMem hm1_not, Finset.card_insert_of_notMem hm2_not_tail,
      htail_card]; omega
  let term (S : Finset (Fin k)) : ℝ :=
    ∏ m : Fin k, (if m ∈ S then vBeta k m 0 else vBeta k m 1)
  have hsplit_univ :
      insert m0 (insert m1 (insert m2 tailSet)) = (Finset.univ : Finset (Fin k)) := by
    ext m
    simp only [Finset.mem_insert, tailSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_cases h0 : m.1 = 0
    · left; exact Fin.ext h0
    · by_cases h1 : m.1 = 1
      · right; left; exact Fin.ext h1
      · by_cases h2 : m.1 = 2
        · right; right; left; exact Fin.ext h2
        · right; right; right; omega
  have hterm_eval (S : Finset (Fin k)) (hm0S : m0 ∉ S) (htailS : ∀ m ∈ tailSet, m ∈ S) :
      term S =
        (if m1 ∈ S then (1 : ℝ) else -1) * (if m2 ∈ S then (1 : ℝ) else 1) := by
    dsimp only [term]
    rw [← hsplit_univ]
    have hnot0 : m0 ∉ insert m1 (insert m2 tailSet) := by
      simp [Finset.mem_insert, hm01, hm02, hm0_not_tail]
    have hnot1 : m1 ∉ insert m2 tailSet := by
      simp [Finset.mem_insert, hm12, hm1_not_tail]
    rw [Finset.prod_insert hnot0, Finset.prod_insert hnot1, Finset.prod_insert hm2_not_tail]
    have hprod_tail :
        (∏ m ∈ tailSet, (if m ∈ S then vBeta k m 0 else vBeta k m 1)) = 1 := by
      refine Finset.prod_eq_one fun m hm => ?_
      have hmS : m ∈ S := htailS m hm
      have hm3 : 3 ≤ m.1 := (Finset.mem_filter.mp hm).2
      rw [ite_eq_left hmS]
      unfold vBeta
      split_ifs <;> first | (exfalso; omega) | rfl
    rw [hprod_tail, mul_one, ite_eq_right hm0S]
    have hv0 : vBeta k m0 1 = 1 := by unfold vBeta; dsimp [m0]
    have hv10 : vBeta k m1 0 = 1 := by unfold vBeta; dsimp [m1]
    have hv11 : vBeta k m1 1 = -1 := by unfold vBeta; dsimp [m1]
    have hv20 : vBeta k m2 0 = 1 := by unfold vBeta; dsimp [m2]
    have hv21 : vBeta k m2 1 = 1 := by unfold vBeta; dsimp [m2]
    by_cases h1 : m1 ∈ S <;> by_cases h2 : m2 ∈ S <;>
      simp [h1, h2, hv0, hv10, hv11, hv20, hv21]
  let cand : Finset (Finset (Fin k)) := {S00, S10, S01, S11}
  unfold polySymCoeff
  change ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card = i.1), term S = wBeta k i
  have hsub_zero :
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card = i.1), term S) =
        ∑ S ∈ cand.filter (fun S : Finset (Fin k) => S.card = i.1), term S := by
    symm
    refine Finset.sum_subset (fun S hS => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      exact hS.2) fun S hS hnot => ?_
    have hcardS : S.card = i.1 := (Finset.mem_filter.mp hS).2
    have hnot_cand : S ∉ cand := fun hc => hnot (Finset.mem_filter.mpr ⟨hc, hcardS⟩)
    by_cases hm0S : m0 ∈ S
    · refine Finset.prod_eq_zero (Finset.mem_univ m0) ?_
      rw [ite_eq_left hm0S]; unfold vBeta; dsimp [m0]
    · by_cases htailS : ∀ m ∈ tailSet, m ∈ S
      · exfalso
        apply hnot_cand
        have hS_eq :
            S = if m1 ∈ S then (if m2 ∈ S then S11 else S10)
                else (if m2 ∈ S then S01 else S00) := by
          ext m
          by_cases h0 : m = m0
          · subst h0
            by_cases h1 : m1 ∈ S <;> by_cases h2 : m2 ∈ S <;>
              simp [h1, h2, hm0S, S00, S10, S01, S11, hm01, hm02, hm0_not_tail]
          · by_cases h1m : m = m1
            · subst h1m
              by_cases h1 : m1 ∈ S <;> by_cases h2 : m2 ∈ S <;>
                simp [h1, h2, S00, S10, S01, S11, hm12, hm1_not_tail]
            · by_cases h2m : m = m2
              · subst h2m
                by_cases h1 : m1 ∈ S <;> by_cases h2 : m2 ∈ S <;>
                  simp [h1, h2, S00, S10, S01, S11, hm12.symm, hm2_not_tail]
              · have hm_tail : m ∈ tailSet := by
                  have hne0 : m.1 ≠ 0 := fun h => h0 (Fin.ext h)
                  have hne1 : m.1 ≠ 1 := fun h => h1m (Fin.ext h)
                  have hne2 : m.1 ≠ 2 := fun h => h2m (Fin.ext h)
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ m, by omega⟩
                have hmS : m ∈ S := htailS m hm_tail
                by_cases h1 : m1 ∈ S <;> by_cases h2 : m2 ∈ S <;>
                  simp [h1, h2, S00, S10, S01, S11, hm_tail, hmS]
        by_cases h1 : m1 ∈ S <;> by_cases h2 : m2 ∈ S <;>
          (simp only [h1, h2, ↓reduceIte] at hS_eq; simp [cand, hS_eq])
      · push Not at htailS
        obtain ⟨m, hm_tail, hm_notS⟩ := htailS
        refine Finset.prod_eq_zero (Finset.mem_univ m) ?_
        rw [ite_eq_right hm_notS]
        have hm3 : 3 ≤ m.1 := (Finset.mem_filter.mp hm_tail).2
        unfold vBeta
        split_ifs <;> first | (exfalso; omega) | rfl
  rw [hsub_zero, Finset.sum_filter]
  have hne_00_10 : S00 ≠ S10 := by intro h; rw [h] at hcard00; omega
  have hne_00_01 : S00 ≠ S01 := by intro h; rw [h] at hcard00; omega
  have hne_00_11 : S00 ≠ S11 := by intro h; rw [h] at hcard00; omega
  have hne_10_01 : S10 ≠ S01 := by
    intro h
    have hmem : m1 ∈ S01 := h ▸ Finset.mem_insert_self m1 tailSet
    simp [S01, hm12, hm1_not_tail] at hmem
  have hne_10_11 : S10 ≠ S11 := by intro h; rw [h] at hcard10; omega
  have hne_01_11 : S01 ≠ S11 := by intro h; rw [h] at hcard01; omega
  have hnot_00 : S00 ∉ ({S10, S01, S11} : Finset (Finset (Fin k))) := by
    simp [hne_00_10, hne_00_01, hne_00_11]
  have hnot_10 : S10 ∉ ({S01, S11} : Finset (Finset (Fin k))) := by
    simp [hne_10_01, hne_10_11]
  have hnot_01 : S01 ∉ ({S11} : Finset (Finset (Fin k))) := by
    simp [hne_01_11]
  dsimp only [cand]
  rw [Finset.sum_insert hnot_00, Finset.sum_insert hnot_10, Finset.sum_insert hnot_01,
    Finset.sum_singleton]
  have ht00 : term S00 = -1 := by
    rw [hterm_eval S00 hm0_not_tail (fun _ h => h)]
    simp [S00, hm1_not_tail, hm2_not_tail]
  have ht10 : term S10 = 1 := by
    rw [hterm_eval S10 (by simp [S10, hm01, hm0_not_tail])
      (fun _ h => Finset.mem_insert_of_mem h)]
    simp [S10, hm2_not_tail, hm12.symm]
  have ht01 : term S01 = -1 := by
    rw [hterm_eval S01 (by simp [S01, hm02, hm0_not_tail])
      (fun _ h => Finset.mem_insert_of_mem h)]
    simp [S01, hm1_not_tail, hm12]
  have ht11 : term S11 = 1 := by
    rw [hterm_eval S11 (by simp [S11, hm01, hm02, hm0_not_tail])
      (fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))]
    simp [S11]
  rw [hcard00, hcard10, hcard01, hcard11, ht00, ht10, ht01, ht11]
  unfold wBeta
  by_cases hi1 : i.1 = k - 1
  · have h1 : ¬(k - 3 = i.1) := by omega
    have h2 : ¬(k - 2 = i.1) := by omega
    have h3 : k - 1 = i.1 := hi1.symm
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h2, ite_eq_left h3, ite_eq_left hi1]
    ring
  · by_cases hi3 : i.1 = k - 3
    · have h1 : k - 3 = i.1 := hi3.symm
      have h2 : ¬(k - 2 = i.1) := by omega
      have h3 : ¬(k - 1 = i.1) := by omega
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h2, ite_eq_right h3,
        ite_eq_right hi1, ite_eq_left hi3]
      ring
    · by_cases hi2 : k - 2 = i.1
      · have h1 : ¬(k - 3 = i.1) := by omega
        have h3 : ¬(k - 1 = i.1) := by omega
        rw [ite_eq_right h1, ite_eq_left hi2, ite_eq_left hi2, ite_eq_right h3,
          ite_eq_right hi1, ite_eq_right hi3]
        ring
      · have h1 : ¬(k - 3 = i.1) := fun h => hi3 h.symm
        have h3 : ¬(k - 1 = i.1) := fun h => hi1 h.symm
        rw [ite_eq_right h1, ite_eq_right hi2, ite_eq_right hi2, ite_eq_right h3,
          ite_eq_right hi1, ite_eq_right hi3]
        ring

/-- Four-monomial codimension-`k` witness equal to `∏_{r < k} rankOneDivisor (vBeta k r)`. -/
def betaStar4
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    (k : ℕ) : TorusDeRhamCohomology (powerLattice L 2) (2 * k) :=
  canMonomial L R k (k - 1) 1 +
    ((2 : ℝ) : ℂ) • canMonomial L R k (k - 2) 2 +
    canMonomial L R k (k - 3) 3 -
    canMonomial L R k (k - 3) 1

theorem betaStar4_mem_canonicalCycleSpace
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L) (k : ℕ) :
    betaStar4 L R k ∈ CanonicalCycleSpace L R 2 k := by
  unfold betaStar4
  refine canonicalCycleSpace_sub L R 2 k ?_ (canMonomial_mem_canonicalCycleSpace L R k (k - 3) 1)
  refine canonicalCycleSpace_add L R 2 k ?_ (canMonomial_mem_canonicalCycleSpace L R k (k - 3) 3)
  refine canonicalCycleSpace_add L R 2 k (canMonomial_mem_canonicalCycleSpace L R k (k - 1) 1) ?_
  exact canonicalCycleSpace_real_smul L R 2 k 2
    (canMonomial_mem_canonicalCycleSpace L R k (k - 2) 2)

theorem hermiteSymBlock_betaStar4
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g k : ℕ} (hk3 : 3 ≤ k) (hkg : k ≤ g) (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u)
    (i j : Fin (k + 1)) :
    hermiteSymBlock L hkg u (betaStar4 L R k) i j =
      (Nat.factorial k : ℝ) * wBeta k i * wBeta k j := by
  unfold betaStar4
  rw [hermiteSymBlock_sub, hermiteSymBlock_add, hermiteSymBlock_add, hermiteSymBlock_real_smul]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hermiteSymBlock_canMonomial L R hkg hB u hu (by omega : (k - 1) + 1 ≤ k) i j,
    hermiteSymBlock_canMonomial L R hkg hB u hu (by omega : (k - 2) + 2 ≤ k) i j,
    hermiteSymBlock_canMonomial L R hkg hB u hu (by omega : (k - 3) + 3 ≤ k) i j,
    hermiteSymBlock_canMonomial L R hkg hB u hu (by omega : (k - 3) + 1 ≤ k) i j]
  have hd1 : k - ((k - 1) + 1) = 0 := by omega
  have hd2 : k - ((k - 2) + 2) = 0 := by omega
  have hd3 : k - ((k - 3) + 3) = 0 := by omega
  have hd4 : k - ((k - 3) + 1) = 2 := by omega
  rw [hd1, hd2, hd3, hd4]
  have hw_eval (x : Fin (k + 1)) :
      wBeta k x = if x.1 = k - 1 then 1 else if x.1 = k - 3 then -1 else 0 := rfl
  rw [hw_eval i, hw_eval j]
  by_cases hi1 : i.1 = k - 1
  · rw [ite_eq_left hi1]
    by_cases hj1 : j.1 = k - 1
    · rw [ite_eq_left hj1]
      have h1 : k - 1 ≤ i.1 ∧ i.1 ≤ k - 1 + 0 ∧ i.1 + j.1 = 2 * (k - 1) + 0 := by omega
      have h2 : ¬(k - 2 ≤ i.1 ∧ i.1 ≤ k - 2 + 0 ∧ i.1 + j.1 = 2 * (k - 2) + 0) := by omega
      have h3 : ¬(k - 3 ≤ i.1 ∧ i.1 ≤ k - 3 + 0 ∧ i.1 + j.1 = 2 * (k - 3) + 0) := by omega
      have h4 : ¬(k - 3 ≤ i.1 ∧ i.1 ≤ k - 3 + 2 ∧ i.1 + j.1 = 2 * (k - 3) + 2) := by omega
      have hch : i.1 - (k - 1) = 0 := by omega
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, hch,
        Nat.choose_zero_right, Nat.cast_one]
      ring
    · rw [ite_eq_right hj1]
      by_cases hj3 : j.1 = k - 3
      · rw [ite_eq_left hj3]
        have h1 : ¬(k - 1 ≤ i.1 ∧ i.1 ≤ k - 1 + 0 ∧ i.1 + j.1 = 2 * (k - 1) + 0) := by omega
        have h2 : ¬(k - 2 ≤ i.1 ∧ i.1 ≤ k - 2 + 0 ∧ i.1 + j.1 = 2 * (k - 2) + 0) := by omega
        have h3 : ¬(k - 3 ≤ i.1 ∧ i.1 ≤ k - 3 + 0 ∧ i.1 + j.1 = 2 * (k - 3) + 0) := by omega
        have h4 : k - 3 ≤ i.1 ∧ i.1 ≤ k - 3 + 2 ∧ i.1 + j.1 = 2 * (k - 3) + 2 := by omega
        have hch : i.1 - (k - 3) = 2 := by omega
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4, hch,
          Nat.choose_self, Nat.cast_one]
        ring
      · rw [ite_eq_right hj3]
        have h1 : ¬(k - 1 ≤ i.1 ∧ i.1 ≤ k - 1 + 0 ∧ i.1 + j.1 = 2 * (k - 1) + 0) := by omega
        have h2 : ¬(k - 2 ≤ i.1 ∧ i.1 ≤ k - 2 + 0 ∧ i.1 + j.1 = 2 * (k - 2) + 0) := by omega
        have h3 : ¬(k - 3 ≤ i.1 ∧ i.1 ≤ k - 3 + 0 ∧ i.1 + j.1 = 2 * (k - 3) + 0) := by omega
        have h4 : ¬(k - 3 ≤ i.1 ∧ i.1 ≤ k - 3 + 2 ∧ i.1 + j.1 = 2 * (k - 3) + 2) := by omega
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
        ring
  · rw [ite_eq_right hi1]
    by_cases hi3 : i.1 = k - 3
    · rw [ite_eq_left hi3]
      by_cases hj1 : j.1 = k - 1
      · rw [ite_eq_left hj1]
        have h1 : ¬(k - 1 ≤ i.1 ∧ i.1 ≤ k - 1 + 0 ∧ i.1 + j.1 = 2 * (k - 1) + 0) := by omega
        have h2 : ¬(k - 2 ≤ i.1 ∧ i.1 ≤ k - 2 + 0 ∧ i.1 + j.1 = 2 * (k - 2) + 0) := by omega
        have h3 : ¬(k - 3 ≤ i.1 ∧ i.1 ≤ k - 3 + 0 ∧ i.1 + j.1 = 2 * (k - 3) + 0) := by omega
        have h4 : k - 3 ≤ i.1 ∧ i.1 ≤ k - 3 + 2 ∧ i.1 + j.1 = 2 * (k - 3) + 2 := by omega
        have hch : i.1 - (k - 3) = 0 := by omega
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4, hch,
          Nat.choose_zero_right, Nat.cast_one]
        ring
      · rw [ite_eq_right hj1]
        by_cases hj3 : j.1 = k - 3
        · rw [ite_eq_left hj3]
          have h1 : ¬(k - 1 ≤ i.1 ∧ i.1 ≤ k - 1 + 0 ∧ i.1 + j.1 = 2 * (k - 1) + 0) := by omega
          have h2 : ¬(k - 2 ≤ i.1 ∧ i.1 ≤ k - 2 + 0 ∧ i.1 + j.1 = 2 * (k - 2) + 0) := by omega
          have h3 : k - 3 ≤ i.1 ∧ i.1 ≤ k - 3 + 0 ∧ i.1 + j.1 = 2 * (k - 3) + 0 := by omega
          have h4 : ¬(k - 3 ≤ i.1 ∧ i.1 ≤ k - 3 + 2 ∧ i.1 + j.1 = 2 * (k - 3) + 2) := by omega
          have hch : i.1 - (k - 3) = 0 := by omega
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, ite_eq_right h4, hch,
            Nat.choose_zero_right, Nat.cast_one]
          ring
        · rw [ite_eq_right hj3]
          have h1 : ¬(k - 1 ≤ i.1 ∧ i.1 ≤ k - 1 + 0 ∧ i.1 + j.1 = 2 * (k - 1) + 0) := by omega
          have h2 : ¬(k - 2 ≤ i.1 ∧ i.1 ≤ k - 2 + 0 ∧ i.1 + j.1 = 2 * (k - 2) + 0) := by omega
          have h3 : ¬(k - 3 ≤ i.1 ∧ i.1 ≤ k - 3 + 0 ∧ i.1 + j.1 = 2 * (k - 3) + 0) := by omega
          have h4 : ¬(k - 3 ≤ i.1 ∧ i.1 ≤ k - 3 + 2 ∧ i.1 + j.1 = 2 * (k - 3) + 2) := by omega
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
          ring
    · rw [ite_eq_right hi3]
      by_cases hi2 : i.1 = k - 2 ∧ j.1 = k - 2
      · have h1 : ¬(k - 1 ≤ i.1 ∧ i.1 ≤ k - 1 + 0 ∧ i.1 + j.1 = 2 * (k - 1) + 0) := by omega
        have h2 : k - 2 ≤ i.1 ∧ i.1 ≤ k - 2 + 0 ∧ i.1 + j.1 = 2 * (k - 2) + 0 := by omega
        have h3 : ¬(k - 3 ≤ i.1 ∧ i.1 ≤ k - 3 + 0 ∧ i.1 + j.1 = 2 * (k - 3) + 0) := by omega
        have h4 : k - 3 ≤ i.1 ∧ i.1 ≤ k - 3 + 2 ∧ i.1 + j.1 = 2 * (k - 3) + 2 := by omega
        have hch2 : i.1 - (k - 2) = 0 := by omega
        have hch4 : i.1 - (k - 3) = 1 := by omega
        rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h3, ite_eq_left h4, hch2, hch4,
          Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, Nat.cast_ofNat]
        ring
      · have h1 : ¬(k - 1 ≤ i.1 ∧ i.1 ≤ k - 1 + 0 ∧ i.1 + j.1 = 2 * (k - 1) + 0) := by omega
        have h2 : ¬(k - 2 ≤ i.1 ∧ i.1 ≤ k - 2 + 0 ∧ i.1 + j.1 = 2 * (k - 2) + 0) := by omega
        have h3 : ¬(k - 3 ≤ i.1 ∧ i.1 ≤ k - 3 + 0 ∧ i.1 + j.1 = 2 * (k - 3) + 0) := by omega
        have h4 : ¬(k - 3 ≤ i.1 ∧ i.1 ≤ k - 3 + 2 ∧ i.1 + j.1 = 2 * (k - 3) + 2) := by omega
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
        ring

theorem betaStar4_eq_iterCup_vBeta
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g k : ℕ} (hk3 : 3 ≤ k) (hkg : k ≤ g) (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u) :
    betaStar4 L R k =
      torusIterCupProduct (powerLattice L 2) k (fun r => rankOneDivisor L R 2 (vBeta k r)) := by
  have hprod_can :
      torusIterCupProduct (powerLattice L 2) k (fun r => rankOneDivisor L R 2 (vBeta k r)) ∈
        CanonicalCycleSpace L R 2 k :=
    torusIterCupProduct_mem_canonicalCycleSpace L R 2 k _ fun r =>
      divisorOfSymMatrix_mem_canonicalDivisorSpace L R 2 _
  refine hermiteSymBlock_injective_on_canonical L R hkg hB u hu
    (betaStar4_mem_canonicalCycleSpace L R k) hprod_can ?_
  ext i j
  rw [hermiteSymBlock_betaStar4 L R hk3 hkg hB u hu i j,
    hermiteSymBlock_iterCup_rankOneDivisor L R hkg hB u hu (vBeta k) i j,
    polySymCoeff_vBeta hk3 i, polySymCoeff_vBeta hk3 j]

theorem betaStar4_mem_semiCanonical
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g k : ℕ} (hk3 : 3 ≤ k) (hkg : k ≤ g) (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u) :
    betaStar4 L R k ∈ SemiCanonicalCone L R 2 k := by
  rw [betaStar4_eq_iterCup_vBeta L R hk3 hkg hB u hu]
  have hsym :
      torusIterCupProduct (powerLattice L 2) k (fun r => rankOneDivisor L R 2 (vBeta k r)) ∈
        SymPsef1CanonicalCone L R 2 k := by
    have hprod :
        torusIterCupProduct (powerLattice L 2) k (fun r => rankOneDivisor L R 2 (vBeta k r)) ∈
          RankOneProductCone L R 2 k := by
      refine ⟨1, fun _ => 1, fun _ r => vBeta k r, fun _ => by norm_num, ?_⟩
      simp
    rw [symPsef1Canonical_two_eq_rankOneProductCone L R (by omega : 1 ≤ g) hB k]
    exact hprod
  exact strongCanonical_subset_semiCanonical L R 2 k
    (symPsef1Canonical_subset_strongCanonical L R 2 k hsym)

end DualBetaWitness

/-! ### 2. Codimension-`(2g - k)` witness `alphaStar` and Pascal kernel duality (`3 ≤ k < g`) -/

section AlphaStarKernelDuality

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]

def alphaCoeff1 (g k : ℕ) : ℝ :=
  (((k - 1) * (k - 2) : ℕ) : ℝ) /
    ((Nat.factorial (g - k + 1) : ℝ) * (Nat.factorial (g - 1) : ℝ))

def alphaCoeff2 (g k : ℕ) : ℝ :=
  (4 * ((k - 2 : ℕ) : ℝ) - 2 * ((g - k : ℕ) : ℝ)) /
    ((Nat.factorial (g - k + 2) : ℝ) * (Nat.factorial (g - 2) : ℝ))

def alphaCoeff3 (g k : ℕ) : ℝ :=
  (6 : ℝ) / ((Nat.factorial (g - k + 3) : ℝ) * (Nat.factorial (g - 3) : ℝ))

def alphaCoeff4 (g k : ℕ) : ℝ :=
  -(1 : ℝ) / ((Nat.factorial (g - k + 1) : ℝ) * (Nat.factorial (g - 3) : ℝ))

/-- Four-monomial codimension-`(2g - k)` counterexample for `3 ≤ k < g`. -/
def alphaStar
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    (g k : ℕ) : TorusDeRhamCohomology (powerLattice L 2) (2 * (2 * g - k)) :=
  (alphaCoeff1 g k : ℂ) • canMonomial L R (2 * g - k) (g - k + 1) (g - 1) +
    (alphaCoeff2 g k : ℂ) • canMonomial L R (2 * g - k) (g - k + 2) (g - 2) +
    (alphaCoeff3 g k : ℂ) • canMonomial L R (2 * g - k) (g - k + 3) (g - 3) +
    (alphaCoeff4 g k : ℂ) • canMonomial L R (2 * g - k) (g - k + 1) (g - 3)

theorem alphaStar_mem_canonicalCycleSpace
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    (g k : ℕ) :
    alphaStar L R g k ∈ CanonicalCycleSpace L R 2 (2 * g - k) := by
  unfold alphaStar
  refine canonicalCycleSpace_add L R 2 (2 * g - k) ?_
    (canonicalCycleSpace_real_smul L R 2 (2 * g - k) (alphaCoeff4 g k)
      (canMonomial_mem_canonicalCycleSpace L R (2 * g - k) (g - k + 1) (g - 3)))
  refine canonicalCycleSpace_add L R 2 (2 * g - k) ?_
    (canonicalCycleSpace_real_smul L R 2 (2 * g - k) (alphaCoeff3 g k)
      (canMonomial_mem_canonicalCycleSpace L R (2 * g - k) (g - k + 3) (g - 3)))
  refine canonicalCycleSpace_add L R 2 (2 * g - k)
    (canonicalCycleSpace_real_smul L R 2 (2 * g - k) (alphaCoeff1 g k)
      (canMonomial_mem_canonicalCycleSpace L R (2 * g - k) (g - k + 1) (g - 1)))
    (canonicalCycleSpace_real_smul L R 2 (2 * g - k) (alphaCoeff2 g k)
      (canMonomial_mem_canonicalCycleSpace L R (2 * g - k) (g - k + 2) (g - 2)))

/-- Scalar `fMon` pairing kernel of `betaStar4 k`. -/
def fBeta4 (k t n00 n11 : ℕ) : ℝ :=
  fMon k (k - 1) 1 t n00 n11 +
    2 * fMon k (k - 2) 2 t n00 n11 +
    fMon k (k - 3) 3 t n00 n11 -
    fMon k (k - 3) 1 t n00 n11

/-- Scalar `fMon` pairing kernel of `alphaStar g k`. -/
def fAlphaStar (g k dA n00 n11 : ℕ) : ℝ :=
  alphaCoeff1 g k * fMon (2 * g - k) (g - k + 1) (g - 1) dA n00 n11 +
    alphaCoeff2 g k * fMon (2 * g - k) (g - k + 2) (g - 2) dA n00 n11 +
    alphaCoeff3 g k * fMon (2 * g - k) (g - k + 3) (g - 3) dA n00 n11 +
    alphaCoeff4 g k * fMon (2 * g - k) (g - k + 1) (g - 3) dA n00 n11

theorem fAlphaStar_base_nosign {g k n00 n11 : ℕ} (hk3 : 3 ≤ k) (hkg : k < g)
    (hsum : n00 + n11 ≤ k) :
    fAlphaStar g k (g - k) n00 n11 =
      fBeta4 k 0 n11 n00 / (Nat.factorial (k - 3) : ℝ) := by
  have hfac_ne (n : ℕ) : (Nat.factorial n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have ht1 :
      alphaCoeff1 g k * fMon (2 * g - k) (g - k + 1) (g - 1) (g - k) n00 n11 =
        if n00 = 1 ∧ n11 = k - 1 then (((k - 1) * (k - 2) : ℕ) : ℝ) else 0 := by
    unfold fMon
    by_cases hc : n00 = 1 ∧ n11 = k - 1
    · rcases hc with ⟨rfl, rfl⟩
      have hcond : 1 ≤ g - k + 1 ∧ k - 1 ≤ g - 1 ∧ (g - k + 1) - 1 = (g - 1) - (k - 1) ∧
          (g - k + 1) - 1 ≤ g - k ∧
          (g - k + 1) + (g - 1) + 2 * ((g - k) - ((g - k + 1) - 1)) ≤ 2 * g - k := by omega
      rw [ite_eq_left hcond, ite_eq_left ⟨rfl, rfl⟩]
      have hsub1 : (g - k + 1) - 1 = g - k := by omega
      have hsub2 : (g - k) - (g - k) = 0 := by omega
      have hsub3 : (2 * g - k) - ((g - k + 1) + (g - 1)) = 0 := by omega
      rw [hsub1, hsub2, hsub3, Nat.choose_self, Nat.factorial_zero]
      unfold alphaCoeff1
      have hf1 := hfac_ne (g - k + 1)
      have hf2 := hfac_ne (g - 1)
      field_simp [hf1, hf2]
      ring
    · have hnot : ¬(n00 ≤ g - k + 1 ∧ n11 ≤ g - 1 ∧ (g - k + 1) - n00 = (g - 1) - n11 ∧
          (g - k + 1) - n00 ≤ g - k ∧
          (g - k + 1) + (g - 1) + 2 * ((g - k) - ((g - k + 1) - n00)) ≤ 2 * g - k) := by
        intro h; exact hc ⟨by omega, by omega⟩
      rw [ite_eq_right hnot, ite_eq_right hc, mul_zero]
  have ht2 :
      alphaCoeff2 g k * fMon (2 * g - k) (g - k + 2) (g - 2) (g - k) n00 n11 =
        if n00 = 2 ∧ n11 = k - 2 then
          4 * ((k - 2 : ℕ) : ℝ) - 2 * ((g - k : ℕ) : ℝ)
        else 0 := by
    unfold fMon
    by_cases hc : n00 = 2 ∧ n11 = k - 2
    · rcases hc with ⟨rfl, rfl⟩
      have hcond : 2 ≤ g - k + 2 ∧ k - 2 ≤ g - 2 ∧ (g - k + 2) - 2 = (g - 2) - (k - 2) ∧
          (g - k + 2) - 2 ≤ g - k ∧
          (g - k + 2) + (g - 2) + 2 * ((g - k) - ((g - k + 2) - 2)) ≤ 2 * g - k := by omega
      rw [ite_eq_left hcond, ite_eq_left ⟨rfl, rfl⟩]
      have hsub1 : (g - k + 2) - 2 = g - k := by omega
      have hsub2 : (g - k) - (g - k) = 0 := by omega
      have hsub3 : (2 * g - k) - ((g - k + 2) + (g - 2)) = 0 := by omega
      rw [hsub1, hsub2, hsub3, Nat.choose_self, Nat.factorial_zero]
      unfold alphaCoeff2
      have hf1 := hfac_ne (g - k + 2)
      have hf2 := hfac_ne (g - 2)
      field_simp [hf1, hf2]
      ring
    · have hnot : ¬(n00 ≤ g - k + 2 ∧ n11 ≤ g - 2 ∧ (g - k + 2) - n00 = (g - 2) - n11 ∧
          (g - k + 2) - n00 ≤ g - k ∧
          (g - k + 2) + (g - 2) + 2 * ((g - k) - ((g - k + 2) - n00)) ≤ 2 * g - k) := by
        intro h; exact hc ⟨by omega, by omega⟩
      rw [ite_eq_right hnot, ite_eq_right hc, mul_zero]
  have ht3 :
      alphaCoeff3 g k * fMon (2 * g - k) (g - k + 3) (g - 3) (g - k) n00 n11 =
        if n00 = 3 ∧ n11 = k - 3 then 6 else 0 := by
    unfold fMon
    by_cases hc : n00 = 3 ∧ n11 = k - 3
    · rcases hc with ⟨rfl, rfl⟩
      have hcond : 3 ≤ g - k + 3 ∧ k - 3 ≤ g - 3 ∧ (g - k + 3) - 3 = (g - 3) - (k - 3) ∧
          (g - k + 3) - 3 ≤ g - k ∧
          (g - k + 3) + (g - 3) + 2 * ((g - k) - ((g - k + 3) - 3)) ≤ 2 * g - k := by omega
      rw [ite_eq_left hcond, ite_eq_left ⟨rfl, rfl⟩]
      have hsub1 : (g - k + 3) - 3 = g - k := by omega
      have hsub2 : (g - k) - (g - k) = 0 := by omega
      have hsub3 : (2 * g - k) - ((g - k + 3) + (g - 3)) = 0 := by omega
      rw [hsub1, hsub2, hsub3, Nat.choose_self, Nat.factorial_zero]
      unfold alphaCoeff3
      have hf1 := hfac_ne (g - k + 3)
      have hf2 := hfac_ne (g - 3)
      field_simp [hf1, hf2]
      ring
    · have hnot : ¬(n00 ≤ g - k + 3 ∧ n11 ≤ g - 3 ∧ (g - k + 3) - n00 = (g - 3) - n11 ∧
          (g - k + 3) - n00 ≤ g - k ∧
          (g - k + 3) + (g - 3) + 2 * ((g - k) - ((g - k + 3) - n00)) ≤ 2 * g - k) := by
        intro h; exact hc ⟨by omega, by omega⟩
      rw [ite_eq_right hnot, ite_eq_right hc, mul_zero]
  have ht4 :
      alphaCoeff4 g k * fMon (2 * g - k) (g - k + 1) (g - 3) (g - k) n00 n11 =
        if n00 = 1 ∧ n11 = k - 3 then -2
        else if n00 = 2 ∧ n11 = k - 2 then 2 * ((g - k : ℕ) : ℝ)
        else 0 := by
    unfold fMon
    by_cases hc1 : n00 = 1 ∧ n11 = k - 3
    · rcases hc1 with ⟨rfl, rfl⟩
      have hcond : 1 ≤ g - k + 1 ∧ k - 3 ≤ g - 3 ∧ (g - k + 1) - 1 = (g - 3) - (k - 3) ∧
          (g - k + 1) - 1 ≤ g - k ∧
          (g - k + 1) + (g - 3) + 2 * ((g - k) - ((g - k + 1) - 1)) ≤ 2 * g - k := by omega
      rw [ite_eq_left hcond, ite_eq_left ⟨rfl, rfl⟩]
      have hsub1 : (g - k + 1) - 1 = g - k := by omega
      have hsub2 : (g - k) - (g - k) = 0 := by omega
      have hsub3 : (2 * g - k) - ((g - k + 1) + (g - 3)) = 2 := by omega
      have hfac2 : Nat.factorial 2 = 2 := by decide
      rw [hsub1, hsub2, hsub3, Nat.choose_self, hfac2]
      unfold alphaCoeff4
      have hf1 := hfac_ne (g - k + 1)
      have hf2 := hfac_ne (g - 3)
      push_cast
      field_simp [hf1, hf2]
    · rw [ite_eq_right hc1]
      by_cases hc2 : n00 = 2 ∧ n11 = k - 2
      · rcases hc2 with ⟨rfl, rfl⟩
        have hcond : 2 ≤ g - k + 1 ∧ k - 2 ≤ g - 3 ∧ (g - k + 1) - 2 = (g - 3) - (k - 2) ∧
            (g - k + 1) - 2 ≤ g - k ∧
            (g - k + 1) + (g - 3) + 2 * ((g - k) - ((g - k + 1) - 2)) ≤ 2 * g - k := by omega
        rw [ite_eq_left hcond, ite_eq_left ⟨rfl, rfl⟩]
        have hsub1 : (g - k + 1) - 2 = g - k - 1 := by omega
        have hsub2 : (g - k) - (g - k - 1) = 1 := by omega
        have hsub3 : (2 * g - k) - ((g - k + 1) + (g - 3)) = 2 := by omega
        have hch : Nat.choose (g - k) (g - k - 1) = g - k := by
          rw [Nat.choose_symm_of_eq_add (by omega : g - k = (g - k - 1) + 1),
            Nat.choose_one_right]
        have hfac2 : Nat.factorial 2 = 2 := by decide
        rw [hsub1, hsub2, hsub3, hch, hfac2]
        unfold alphaCoeff4
        have hf1 := hfac_ne (g - k + 1)
        have hf2 := hfac_ne (g - 3)
        push_cast
        field_simp [hf1, hf2]
      · have hnot : ¬(n00 ≤ g - k + 1 ∧ n11 ≤ g - 3 ∧ (g - k + 1) - n00 = (g - 3) - n11 ∧
            (g - k + 1) - n00 ≤ g - k ∧
            (g - k + 1) + (g - 3) + 2 * ((g - k) - ((g - k + 1) - n00)) ≤ 2 * g - k) := by
          intro h
          have hor : (n00 = 1 ∧ n11 = k - 3) ∨ (n00 = 2 ∧ n11 = k - 2) := by omega
          exact hor.elim hc1 hc2
        rw [ite_eq_right hnot, ite_eq_right hc2, mul_zero]
  unfold fAlphaStar fBeta4
  rw [ht1, ht2, ht3, ht4,
    fMon_zero_double (by omega : (k - 1) + 1 ≤ k),
    fMon_zero_double (by omega : (k - 2) + 2 ≤ k),
    fMon_zero_double (by omega : (k - 3) + 3 ≤ k),
    fMon_zero_double (by omega : (k - 3) + 1 ≤ k)]
  have hkm2 : Nat.factorial (k - 2) = (k - 2) * Nat.factorial (k - 3) := by
    conv_lhs => rw [show k - 2 = (k - 3) + 1 by omega]
    rw [Nat.factorial_succ, show (k - 3) + 1 = k - 2 by omega]
  have hkm1 : Nat.factorial (k - 1) = (k - 1) * ((k - 2) * Nat.factorial (k - 3)) := by
    conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega]
    rw [Nat.factorial_succ, show (k - 2) + 1 = k - 1 by omega, hkm2]
  have hd0a : k - ((k - 1) + 1) = 0 := by omega
  have hd0b : k - ((k - 2) + 2) = 0 := by omega
  have hd0c : k - ((k - 3) + 3) = 0 := by omega
  have hd2d : k - ((k - 3) + 1) = 2 := by omega
  have hf0 : Nat.factorial 0 = 1 := by decide
  have hf1 : Nat.factorial 1 = 1 := by decide
  have hf2 : Nat.factorial 2 = 2 := by decide
  have hf3 : Nat.factorial 3 = 6 := by decide
  rw [hd0a, hd0b, hd0c, hd2d, hf0, hf1, hf2, hf3]
  have hfk3 := hfac_ne (k - 3)
  by_cases hA : n00 = 1 ∧ n11 = k - 1
  · rcases hA with ⟨rfl, rfl⟩
    have hn2 : ¬(1 = 2 ∧ k - 1 = k - 2) := by omega
    have hn3 : ¬(1 = 3 ∧ k - 1 = k - 3) := by omega
    have hn4 : ¬(1 = 1 ∧ k - 1 = k - 3) := by omega
    have hm1 : k - 1 = k - 1 ∧ 1 = 1 := ⟨rfl, rfl⟩
    have hm2 : ¬(k - 1 = k - 2 ∧ 1 = 2) := by omega
    have hm3 : ¬(k - 1 = k - 3 ∧ 1 = 3) := by omega
    have hm4 : ¬(k - 1 = k - 3 ∧ 1 = 1) := by omega
    rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_right hn2, ite_eq_right hn3, ite_eq_right hn4,
      ite_eq_right hn2, ite_eq_left hm1, ite_eq_right hm2, ite_eq_right hm3, ite_eq_right hm4,
      hkm1]
    push_cast
    field_simp [hfk3]
    ring
  · rw [ite_eq_right hA]
    by_cases hB : n00 = 2 ∧ n11 = k - 2
    · rcases hB with ⟨rfl, rfl⟩
      have hn3 : ¬(2 = 3 ∧ k - 2 = k - 3) := by omega
      have hn4 : ¬(2 = 1 ∧ k - 2 = k - 3) := by omega
      have hm1 : ¬(k - 2 = k - 1 ∧ 2 = 1) := by omega
      have hm2 : k - 2 = k - 2 ∧ 2 = 2 := ⟨rfl, rfl⟩
      have hm3 : ¬(k - 2 = k - 3 ∧ 2 = 3) := by omega
      have hm4 : ¬(k - 2 = k - 3 ∧ 2 = 1) := by omega
      rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_right hn3, ite_eq_right hn4, ite_eq_left ⟨rfl, rfl⟩,
        ite_eq_right hm1, ite_eq_left hm2, ite_eq_right hm3, ite_eq_right hm4, hkm2]
      push_cast
      field_simp [hfk3]
      ring
    · rw [ite_eq_right hB]
      by_cases hC : n00 = 3 ∧ n11 = k - 3
      · rcases hC with ⟨rfl, rfl⟩
        have hn4 : ¬(3 = 1 ∧ k - 3 = k - 3) := by omega
        have hn2 : ¬(3 = 2 ∧ k - 3 = k - 2) := by omega
        have hm1 : ¬(k - 3 = k - 1 ∧ 3 = 1) := by omega
        have hm2 : ¬(k - 3 = k - 2 ∧ 3 = 2) := by omega
        have hm3 : k - 3 = k - 3 ∧ 3 = 3 := ⟨rfl, rfl⟩
        have hm4 : ¬(k - 3 = k - 3 ∧ 3 = 1) := by omega
        rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_right hn4, ite_eq_right hn2,
          ite_eq_right hm1, ite_eq_right hm2, ite_eq_left hm3, ite_eq_right hm4]
        push_cast
        field_simp [hfk3]
        ring
      · rw [ite_eq_right hC]
        by_cases hD : n00 = 1 ∧ n11 = k - 3
        · rcases hD with ⟨rfl, rfl⟩
          have hm1 : ¬(k - 3 = k - 1 ∧ 1 = 1) := by omega
          have hm2 : ¬(k - 3 = k - 2 ∧ 1 = 2) := by omega
          have hm3 : ¬(k - 3 = k - 3 ∧ 1 = 3) := by omega
          have hm4 : k - 3 = k - 3 ∧ 1 = 1 := ⟨rfl, rfl⟩
          rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_right hm1, ite_eq_right hm2, ite_eq_right hm3,
            ite_eq_left hm4]
          push_cast
          field_simp [hfk3]
          ring
        · rw [ite_eq_right hD, ite_eq_right hB]
          have hm1 : ¬(n11 = k - 1 ∧ n00 = 1) := fun h => hA ⟨h.2, h.1⟩
          have hm2 : ¬(n11 = k - 2 ∧ n00 = 2) := fun h => hB ⟨h.2, h.1⟩
          have hm3 : ¬(n11 = k - 3 ∧ n00 = 3) := fun h => hC ⟨h.2, h.1⟩
          have hm4 : ¬(n11 = k - 3 ∧ n00 = 1) := fun h => hD ⟨h.2, h.1⟩
          rw [ite_eq_right hm1, ite_eq_right hm2, ite_eq_right hm3, ite_eq_right hm4]
          ring

theorem fAlphaStar_eq_signed_fBeta4 {g k : ℕ} (hk3 : 3 ≤ k) (hkg : k < g) :
    ∀ (t n00 n11 : ℕ), 2 * t + n00 + n11 ≤ k →
      fAlphaStar g k (g - k + t) n00 n11 =
        ((-1 : ℝ) ^ (k - 2 * t - n00 - n11)) * fBeta4 k t n11 n00 /
          (Nat.factorial (k - 3) : ℝ)
  | 0, n00, n11, hsz => by
      have hsum : n00 + n11 ≤ k := by omega
      simp only [Nat.add_zero, Nat.mul_zero, Nat.sub_zero]
      rw [fAlphaStar_base_nosign hk3 hkg hsum]
      have hsign_or_zero :
          fBeta4 k 0 n11 n00 = ((-1 : ℝ) ^ (k - n00 - n11)) * fBeta4 k 0 n11 n00 := by
        unfold fBeta4
        rw [fMon_zero_double (by omega : (k - 1) + 1 ≤ k),
          fMon_zero_double (by omega : (k - 2) + 2 ≤ k),
          fMon_zero_double (by omega : (k - 3) + 3 ≤ k),
          fMon_zero_double (by omega : (k - 3) + 1 ≤ k)]
        by_cases h1 : n11 = k - 1 ∧ n00 = 1
        · rcases h1 with ⟨rfl, rfl⟩
          have he : k - 1 - (k - 1) = 0 := by omega
          rw [he]; ring
        · by_cases h2 : n11 = k - 2 ∧ n00 = 2
          · rcases h2 with ⟨rfl, rfl⟩
            have he : k - 2 - (k - 2) = 0 := by omega
            rw [he]; ring
          · by_cases h3 : n11 = k - 3 ∧ n00 = 3
            · rcases h3 with ⟨rfl, rfl⟩
              have he : k - 3 - (k - 3) = 0 := by omega
              rw [he]; ring
            · by_cases h4 : n11 = k - 3 ∧ n00 = 1
              · rcases h4 with ⟨rfl, rfl⟩
                have he : k - 1 - (k - 3) = 2 := by omega
                rw [he]; norm_num
              · simp [h1, h2, h3, h4]
      conv_lhs => rw [hsign_or_zero]
  | t + 1, n00, n11, hsz => by
      have hsz_m : 2 * ((g - k + t) + 1) + n00 + n11 ≤ 2 * g - k := by omega
      have hsz_k : 2 * (t + 1) + n11 + n00 ≤ k := by omega
      have hstep_alpha :
          fAlphaStar g k (g - k + (t + 1)) n00 n11 =
            fAlphaStar g k (g - k + t) (n00 + 1) (n11 + 1) -
              fAlphaStar g k (g - k + t) n00 n11 := by
        rw [show g - k + (t + 1) = (g - k + t) + 1 by omega]
        unfold fAlphaStar
        rw [fMon_pascal_diff (a := g - k + 1) (b := g - 1) hsz_m,
          fMon_pascal_diff (a := g - k + 2) (b := g - 2) hsz_m,
          fMon_pascal_diff (a := g - k + 3) (b := g - 3) hsz_m,
          fMon_pascal_diff (a := g - k + 1) (b := g - 3) hsz_m]
        ring
      have hstep_beta :
          fBeta4 k (t + 1) n11 n00 =
            fBeta4 k t (n11 + 1) (n00 + 1) - fBeta4 k t n11 n00 := by
        unfold fBeta4
        rw [fMon_pascal_diff (a := k - 1) (b := 1) hsz_k,
          fMon_pascal_diff (a := k - 2) (b := 2) hsz_k,
          fMon_pascal_diff (a := k - 3) (b := 3) hsz_k,
          fMon_pascal_diff (a := k - 3) (b := 1) hsz_k]
        ring
      rw [hstep_alpha, hstep_beta,
        fAlphaStar_eq_signed_fBeta4 hk3 hkg t (n00 + 1) (n11 + 1) (by omega),
        fAlphaStar_eq_signed_fBeta4 hk3 hkg t n00 n11 (by omega)]
      have hexp1 : k - 2 * t - (n00 + 1) - (n11 + 1) = k - 2 * (t + 1) - n00 - n11 := by omega
      have hexp2 : k - 2 * t - n00 - n11 = (k - 2 * (t + 1) - n00 - n11) + 2 := by omega
      rw [hexp1, hexp2, pow_add]
      norm_num
      ring

end AlphaStarKernelDuality

/-! ### 3. Evaluation of `hermiteTopSymBlock alphaStar` and rank-`1` property -/

section AlphaStarRankOne

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]

/-- Coefficient vector `e_1 - e_3` on `Fin (k + 1)` (`3 ≤ k`). -/
def wStar (k : ℕ) (i : Fin (k + 1)) : ℝ :=
  if i.1 = 1 then 1 else if i.1 = 3 then -1 else 0

private theorem iterPairContraction_cast_deg'
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (x y : Fin m₁ → W) (ω : W [⋀^Fin (2 * m₁)]→L[ℝ] ℂ) :
    iterPairContraction m₁ x y ω =
      iterPairContraction m₂ (x ∘ finCongr hm.symm) (y ∘ finCongr hm.symm)
        (cast (congrArg (fun n => W [⋀^Fin n]→L[ℝ] ℂ) (congrArg (2 * ·) hm)) ω) := by
  subst hm
  rfl

private theorem cast_canMonomial'
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {m₁ m₂ : ℕ} (hm : m₁ = m₂) (a b : ℕ) :
    cast (congrArg (TorusDeRhamCohomology (powerLattice L 2)) (congrArg (2 * ·) hm))
      (canMonomial L R m₁ a b) = canMonomial L R m₂ a b := by
  subst hm
  rfl

private theorem sum_fBeta4_zero_eq_wBeta {k : ℕ} (hk3 : 3 ≤ k) (i' j' : Fin (k + 1)) :
    (∑ S' ∈ Finset.univ.filter (fun S' : Finset (Fin k) => S'.card = i'.1),
      ∑ T' ∈ Finset.univ.filter (fun T' : Finset (Fin k) => T'.card = j'.1),
        fBeta4 k 0 (S' ∩ T').card (k - (S' ∪ T').card)) =
      (Nat.factorial k : ℝ) * wBeta k i' * wBeta k j' := by
  obtain ⟨L₀, instD, instL, R₀, hB₀⟩ := exists_standard_ppav k
  let _ := instD; let _ := instL
  obtain ⟨u₀, hu₀⟩ := exists_riemannOrthonormalBasis R₀ hB₀
  have hm : 2 * k - k = k := by omega
  have hmon_eq (a b : ℕ) (hab : a + b ≤ k) :
      (∑ S' ∈ Finset.univ.filter (fun S' : Finset (Fin k) => S'.card = i'.1),
        ∑ T' ∈ Finset.univ.filter (fun T' : Finset (Fin k) => T'.card = j'.1),
          fMon k a b 0 (S' ∩ T').card (k - (S' ∪ T').card)) =
        hermiteSymBlock L₀ (le_refl k) u₀ (canMonomial L₀ R₀ k a b) i' j' := by
    have htop :=
      hermiteTopSymBlock_canMonomial L₀ R₀ (le_refl k) hB₀ u₀ hu₀
        (a := a) (b := b) (by omega : a + b ≤ 2 * k - k) i' j'
    have hsub0 : k - k = 0 := Nat.sub_self k
    conv at htop =>
      rhs
      rw [hm, hsub0]
    rw [← htop]
    unfold hermiteTopSymBlock hermiteSymBlock
    rw [← cast_canMonomial' L₀ R₀ hm a b,
      cohom_symm_cast (powerLattice L₀ 2) (congrArg (2 * ·) hm)
        (canMonomial L₀ R₀ (2 * k - k) a b)]
    congr 1
    refine Finset.sum_congr rfl fun S' _ => Finset.sum_congr rfl fun T' _ => ?_
    rw [iterPairContraction_cast_deg' hm]
    have htuple (X : Finset (Fin k)) :
        topSymTupleForSubset (le_refl k) u₀ X ∘ finCongr hm.symm =
          symTupleForSubset (le_refl k) u₀ X := by
      funext r
      have hr : (finCongr hm.symm r).1 < k := r.2
      unfold topSymTupleForSubset symTupleForSubset
      dsimp only [Function.comp_apply]
      rw [dite_eq_left hr]
      have hfin : (⟨(finCongr hm.symm r).1, hr⟩ : Fin k) = r := Fin.ext rfl
      rw [hfin]
    rw [htuple S', htuple T']
  have hsum_split :
      (∑ S' ∈ Finset.univ.filter (fun S' : Finset (Fin k) => S'.card = i'.1),
        ∑ T' ∈ Finset.univ.filter (fun T' : Finset (Fin k) => T'.card = j'.1),
          fBeta4 k 0 (S' ∩ T').card (k - (S' ∪ T').card)) =
        (∑ S' ∈ Finset.univ.filter (fun S' : Finset (Fin k) => S'.card = i'.1),
          ∑ T' ∈ Finset.univ.filter (fun T' : Finset (Fin k) => T'.card = j'.1),
            fMon k (k - 1) 1 0 (S' ∩ T').card (k - (S' ∪ T').card)) +
        2 * (∑ S' ∈ Finset.univ.filter (fun S' : Finset (Fin k) => S'.card = i'.1),
          ∑ T' ∈ Finset.univ.filter (fun T' : Finset (Fin k) => T'.card = j'.1),
            fMon k (k - 2) 2 0 (S' ∩ T').card (k - (S' ∪ T').card)) +
        (∑ S' ∈ Finset.univ.filter (fun S' : Finset (Fin k) => S'.card = i'.1),
          ∑ T' ∈ Finset.univ.filter (fun T' : Finset (Fin k) => T'.card = j'.1),
            fMon k (k - 3) 3 0 (S' ∩ T').card (k - (S' ∪ T').card)) -
        (∑ S' ∈ Finset.univ.filter (fun S' : Finset (Fin k) => S'.card = i'.1),
          ∑ T' ∈ Finset.univ.filter (fun T' : Finset (Fin k) => T'.card = j'.1),
            fMon k (k - 3) 1 0 (S' ∩ T').card (k - (S' ∪ T').card)) := by
    unfold fBeta4
    simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.mul_sum]
  rw [hsum_split,
    hmon_eq (k - 1) 1 (by omega),
    hmon_eq (k - 2) 2 (by omega),
    hmon_eq (k - 3) 3 (by omega),
    hmon_eq (k - 3) 1 (by omega)]
  have hbeta := hermiteSymBlock_betaStar4 L₀ R₀ hk3 (le_refl k) hB₀ u₀ hu₀ i' j'
  unfold betaStar4 at hbeta
  rw [hermiteSymBlock_sub, hermiteSymBlock_add, hermiteSymBlock_add,
    hermiteSymBlock_real_smul] at hbeta
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hbeta
  exact hbeta

theorem hermiteTopSymBlock_alphaStar
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g k : ℕ} (hk3 : 3 ≤ k) (hkg_lt : k < g) (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u)
    (i j : Fin (k + 1)) :
    hermiteTopSymBlock L (Nat.le_of_lt hkg_lt) u (alphaStar L R g k) i j =
      ((Nat.factorial k : ℝ) / (Nat.factorial (k - 3) : ℝ)) * wStar k i * wStar k j := by
  have hkg : k ≤ g := Nat.le_of_lt hkg_lt
  unfold alphaStar
  rw [hermiteTopSymBlock_add, hermiteTopSymBlock_add, hermiteTopSymBlock_add,
    hermiteTopSymBlock_real_smul, hermiteTopSymBlock_real_smul,
    hermiteTopSymBlock_real_smul, hermiteTopSymBlock_real_smul]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hermiteTopSymBlock_canMonomial L R hkg hB u hu (by omega : (g - k + 1) + (g - 1) ≤ 2 * g - k) i j,
    hermiteTopSymBlock_canMonomial L R hkg hB u hu (by omega : (g - k + 2) + (g - 2) ≤ 2 * g - k) i j,
    hermiteTopSymBlock_canMonomial L R hkg hB u hu (by omega : (g - k + 3) + (g - 3) ≤ 2 * g - k) i j,
    hermiteTopSymBlock_canMonomial L R hkg hB u hu (by omega : (g - k + 1) + (g - 3) ≤ 2 * g - k) i j]
  have hcombine :
      alphaCoeff1 g k *
          (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card = i.1),
            ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin k) => T.card = j.1),
              fMon (2 * g - k) (g - k + 1) (g - 1) (g - k) (S ∩ T).card (k - (S ∪ T).card)) +
        alphaCoeff2 g k *
          (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card = i.1),
            ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin k) => T.card = j.1),
              fMon (2 * g - k) (g - k + 2) (g - 2) (g - k) (S ∩ T).card (k - (S ∪ T).card)) +
        alphaCoeff3 g k *
          (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card = i.1),
            ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin k) => T.card = j.1),
              fMon (2 * g - k) (g - k + 3) (g - 3) (g - k) (S ∩ T).card (k - (S ∪ T).card)) +
        alphaCoeff4 g k *
          (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card = i.1),
            ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin k) => T.card = j.1),
              fMon (2 * g - k) (g - k + 1) (g - 3) (g - k) (S ∩ T).card (k - (S ∪ T).card)) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card = i.1),
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin k) => T.card = j.1),
          fAlphaStar g k (g - k) (S ∩ T).card (k - (S ∪ T).card) := by
    unfold fAlphaStar
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  rw [hcombine]
  let i' : Fin (k + 1) := ⟨k - i.1, by have := i.2; omega⟩
  let j' : Fin (k + 1) := ⟨k - j.1, by have := j.2; omega⟩
  let cEquiv : Finset (Fin k) ≃ Finset (Fin k) :=
    { toFun := fun S => Finset.univ \ S
      invFun := fun S => Finset.univ \ S
      left_inv := fun S => by ext x; simp
      right_inv := fun S => by ext x; simp }
  have hterm_rew :
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card = i.1),
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin k) => T.card = j.1),
          fAlphaStar g k (g - k) (S ∩ T).card (k - (S ∪ T).card)) =
      ((Nat.factorial (k - 3) : ℝ))⁻¹ *
        ∑ S' ∈ Finset.univ.filter (fun S' : Finset (Fin k) => S'.card = i'.1),
          ∑ T' ∈ Finset.univ.filter (fun T' : Finset (Fin k) => T'.card = j'.1),
            fBeta4 k 0 (S' ∩ T').card (k - (S' ∪ T').card) := by
    rw [Finset.mul_sum]
    have hbij_card (n : ℕ) (hn : n ≤ k) :
        (Finset.univ.filter (fun S : Finset (Fin k) => S.card = n)).image cEquiv =
          Finset.univ.filter (fun S' : Finset (Fin k) => S'.card = k - n) := by
      ext S'
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨S, rfl, rfl⟩
        dsimp [cEquiv]
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      · intro hcard'
        refine ⟨cEquiv S', ?_, cEquiv.right_inv S'⟩
        dsimp [cEquiv]
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcard']
        omega
    have hi_le : i.1 ≤ k := by have := i.2; omega
    have hj_le : j.1 ≤ k := by have := j.2; omega
    dsimp only [i', j']
    rw [← hbij_card i.1 hi_le, ← hbij_card j.1 hj_le,
      Finset.sum_image (fun _ _ _ _ h => cEquiv.injective h)]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum, Finset.sum_image (fun _ _ _ _ h => cEquiv.injective h)]
    refine Finset.sum_congr rfl fun T _ => ?_
    have hle1 : (S ∩ T).card ≤ (S ∪ T).card :=
      Finset.card_le_card Finset.inter_subset_union
    have hle2 : (S ∪ T).card ≤ k :=
      (Finset.card_le_univ (S ∪ T)).trans_eq (Fintype.card_fin k)
    rw [fAlphaStar_base_nosign hk3 hkg_lt (by omega : (S ∩ T).card + (k - (S ∪ T).card) ≤ k)]
    have hcup_eq : (cEquiv S ∩ cEquiv T) = Finset.univ \ (S ∪ T) := by
      ext x; simp [cEquiv]
    have hcap_eq : (cEquiv S ∪ cEquiv T) = Finset.univ \ (S ∩ T) := by
      ext x; dsimp [cEquiv]; simp only [Finset.mem_union, Finset.mem_sdiff,
        Finset.mem_univ, true_and, Finset.mem_inter]; tauto
    have hcard_c1 : (cEquiv S ∩ cEquiv T).card = k - (S ∪ T).card := by
      rw [hcup_eq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hcard_c2 : k - (cEquiv S ∪ cEquiv T).card = (S ∩ T).card := by
      rw [hcap_eq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      have hle_int : (S ∩ T).card ≤ k := le_trans hle1 hle2
      omega
    rw [hcard_c1, hcard_c2]
    ring
  rw [hterm_rew, sum_fBeta4_zero_eq_wBeta hk3 i' j']
  have hw_eq (idx : Fin (k + 1)) :
      wBeta k ⟨k - idx.1, by have := idx.2; omega⟩ = wStar k idx := by
    unfold wBeta wStar
    dsimp only
    have hidx : idx.1 ≤ k := by have := idx.2; omega
    by_cases h1 : idx.1 = 1
    · have hc1 : k - idx.1 = k - 1 := by omega
      rw [ite_eq_left hc1, ite_eq_left h1]
    · rw [ite_eq_right h1]
      by_cases h3 : idx.1 = 3
      · have hc1 : ¬(k - idx.1 = k - 1) := by omega
        have hc3 : k - idx.1 = k - 3 := by omega
        rw [ite_eq_right hc1, ite_eq_left hc3, ite_eq_left h3]
      · have hc1 : ¬(k - idx.1 = k - 1) := by omega
        have hc3 : ¬(k - idx.1 = k - 3) := by omega
        rw [ite_eq_right hc1, ite_eq_right hc3, ite_eq_right h3]
  rw [hw_eq i, hw_eq j]
  ring

theorem hermiteTopSymBlock_alphaStar_rank_one
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g k : ℕ} (hk3 : 3 ≤ k) (hkg_lt : k < g) (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u) :
    Matrix.rank (hermiteTopSymBlock L (Nat.le_of_lt hkg_lt) u (alphaStar L R g k)) = 1 := by
  have hmat :
      hermiteTopSymBlock L (Nat.le_of_lt hkg_lt) u (alphaStar L R g k) =
        Matrix.of fun i j : Fin (k + 1) =>
          ((Nat.factorial k : ℝ) / (Nat.factorial (k - 3) : ℝ)) * wStar k i * wStar k j := by
    ext i j
    exact hermiteTopSymBlock_alphaStar L R hk3 hkg_lt hB u hu i j
  rw [hmat]
  have hμ : ((Nat.factorial k : ℝ) / (Nat.factorial (k - 3) : ℝ)) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 3)))
  have hw : wStar k ≠ 0 := by
    intro h0
    have h1 := congrFun h0 ⟨1, by omega⟩
    simp [wStar] at h1
  exact matrix_rank_outerProduct_eq_one hμ hw

end AlphaStarRankOne

/-! ### 4. Signed-complement semipositivity transfer: `alphaStar ∈ SemiCanonicalCone` -/

section AlphaStarSemipositive

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]

/-- Complement of a subset of `Fin (2 * g)`. -/
def complFinset (g : ℕ) (X : Finset (Fin (2 * g))) : Finset (Fin (2 * g)) :=
  Finset.univ \ X

theorem complFinset_complFinset {g : ℕ} (X : Finset (Fin (2 * g))) :
    complFinset g (complFinset g X) = X := by
  ext c; simp [complFinset]

theorem complFinset_card {g : ℕ} (X : Finset (Fin (2 * g))) :
    (complFinset g X).card = 2 * g - X.card := by
  unfold complFinset
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]

private theorem codeSiteCount_complFinset {g : ℕ} (X : Finset (Fin (2 * g))) (s : Fin g) :
    codeSiteCount g (complFinset g X) s + codeSiteCount g X s = 2 := by
  let c0 : Fin (2 * g) := ⟨2 * s.1, by omega⟩
  let c1 : Fin (2 * g) := ⟨2 * s.1 + 1, by omega⟩
  change ((if c0 ∈ complFinset g X then 1 else 0) + (if c1 ∈ complFinset g X then 1 else 0)) +
    ((if c0 ∈ X then 1 else 0) + (if c1 ∈ X then 1 else 0)) = 2
  by_cases h0 : c0 ∈ X <;> by_cases h1 : c1 ∈ X <;> simp [complFinset, h0, h1]

private theorem doubleSite_card_compl_rel {g k : ℕ} (hkg : k ≤ g)
    (X : Finset (Fin (2 * g))) (hX : X.card = 2 * g - k) :
    (doubleSiteFinset g X).card =
      g - k + (doubleSiteFinset g (complFinset g X)).card := by
  have hpt (s : Fin g) :
      codeSiteCount g X s +
        (if s ∈ doubleSiteFinset g (complFinset g X) then 1 else 0) =
      1 + (if s ∈ doubleSiteFinset g X then 1 else 0) := by
    let c0 : Fin (2 * g) := ⟨2 * s.1, by omega⟩
    let c1 : Fin (2 * g) := ⟨2 * s.1 + 1, by omega⟩
    simp only [doubleSiteFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    change ((if c0 ∈ X then 1 else 0) + (if c1 ∈ X then 1 else 0)) +
      (if c0 ∈ complFinset g X ∧ c1 ∈ complFinset g X then 1 else 0) =
      1 + (if c0 ∈ X ∧ c1 ∈ X then 1 else 0)
    by_cases h0 : c0 ∈ X <;> by_cases h1 : c1 ∈ X <;> simp [complFinset, h0, h1]
  have hsum := congrArg (fun f : Fin g → ℕ => ∑ s : Fin g, f s) (funext hpt)
  simp only [Finset.sum_add_distrib, sum_codeSiteCount_eq_card, Finset.sum_ite_mem,
    Finset.univ_inter, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at hsum
  omega

private theorem n00SiteFinset_complFinset {g : ℕ} (SA SB : Finset (Fin (2 * g)))
    (hsite : ∀ s : Fin g, codeSiteCount g SA s = codeSiteCount g SB s) :
    n00SiteFinset g (complFinset g SA) (complFinset g SB) = n11SiteFinset g SA SB := by
  ext s
  have hs := hsite s
  let c0 : Fin (2 * g) := ⟨2 * s.1, by omega⟩
  let c1 : Fin (2 * g) := ⟨2 * s.1 + 1, by omega⟩
  simp only [n00SiteFinset, n11SiteFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    complFinset, Finset.mem_sdiff]
  change (c0 ∉ SA ∧ ¬(c1 ∉ SA) ∧ c0 ∉ SB) ↔ (c1 ∈ SA ∧ c0 ∉ SA ∧ c1 ∈ SB)
  have hcnt :
      (if c0 ∈ SA then 1 else 0) + (if c1 ∈ SA then 1 else 0) =
        (if c0 ∈ SB then 1 else 0) + (if c1 ∈ SB then 1 else 0) := hs
  by_cases a0 : c0 ∈ SA <;> by_cases a1 : c1 ∈ SA <;>
    by_cases b0 : c0 ∈ SB <;> by_cases b1 : c1 ∈ SB <;>
    simp_all

private theorem n11SiteFinset_complFinset {g : ℕ} (SA SB : Finset (Fin (2 * g)))
    (hsite : ∀ s : Fin g, codeSiteCount g SA s = codeSiteCount g SB s) :
    n11SiteFinset g (complFinset g SA) (complFinset g SB) = n00SiteFinset g SA SB := by
  ext s
  have hs := hsite s
  let c0 : Fin (2 * g) := ⟨2 * s.1, by omega⟩
  let c1 : Fin (2 * g) := ⟨2 * s.1 + 1, by omega⟩
  simp only [n00SiteFinset, n11SiteFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    complFinset, Finset.mem_sdiff]
  change (c1 ∉ SA ∧ ¬(c0 ∉ SA) ∧ c1 ∉ SB) ↔ (c0 ∈ SA ∧ c1 ∉ SA ∧ c0 ∈ SB)
  have hcnt :
      (if c0 ∈ SA then 1 else 0) + (if c1 ∈ SA then 1 else 0) =
        (if c0 ∈ SB then 1 else 0) + (if c1 ∈ SB then 1 else 0) := hs
  by_cases a0 : c0 ∈ SA <;> by_cases a1 : c1 ∈ SA <;>
    by_cases b0 : c0 ∈ SB <;> by_cases b1 : c1 ∈ SB <;>
    simp_all

/-- Sign factor `∏_{s < g} (-1)^{[2s ∉ X ∧ 2s + 1 ∈ X]}` factoring `(-1)^{k - 2t - n00 - n11}`. -/
def complSign (g : ℕ) (X : Finset (Fin (2 * g))) : ℝ :=
  ∏ s : Fin g,
    if (⟨2 * s.1, by omega⟩ : Fin (2 * g)) ∉ X ∧
        (⟨2 * s.1 + 1, by omega⟩ : Fin (2 * g)) ∈ X then
      (-1 : ℝ)
    else 1

private theorem complSign_mul_eq_pow {g k : ℕ} (hkg : k ≤ g)
    (SA SB : Finset (Fin (2 * g))) (hSA : SA.card = 2 * g - k)
    (hsite : ∀ s : Fin g, codeSiteCount g SA s = codeSiteCount g SB s) :
    ((-1 : ℝ) ^
      (k - 2 * (doubleSiteFinset g (complFinset g SA)).card -
        (n00SiteFinset g SA SB).card - (n11SiteFinset g SA SB).card)) =
      complSign g SA * complSign g SB := by
  let mm (s : Fin g) : ℕ :=
    codeSiteCount g (complFinset g SA) s -
      (2 * (if s ∈ doubleSiteFinset g (complFinset g SA) then 1 else 0) +
        (if s ∈ n00SiteFinset g SA SB then 1 else 0) +
        (if s ∈ n11SiteFinset g SA SB then 1 else 0))
  have hpt_add (s : Fin g) :
      2 * (if s ∈ doubleSiteFinset g (complFinset g SA) then 1 else 0) +
        (if s ∈ n00SiteFinset g SA SB then 1 else 0) +
        (if s ∈ n11SiteFinset g SA SB then 1 else 0) + mm s =
      codeSiteCount g (complFinset g SA) s := by
    have hs := hsite s
    let c0 : Fin (2 * g) := ⟨2 * s.1, by omega⟩
    let c1 : Fin (2 * g) := ⟨2 * s.1 + 1, by omega⟩
    have hle :
        2 * (if s ∈ doubleSiteFinset g (complFinset g SA) then 1 else 0) +
          (if s ∈ n00SiteFinset g SA SB then 1 else 0) +
          (if s ∈ n11SiteFinset g SA SB then 1 else 0) ≤
        codeSiteCount g (complFinset g SA) s := by
      simp only [doubleSiteFinset, n00SiteFinset, n11SiteFinset, Finset.mem_filter,
        Finset.mem_univ, true_and, complFinset, Finset.mem_sdiff, codeSiteCount]
      have hcnt :
          (if c0 ∈ SA then 1 else 0) + (if c1 ∈ SA then 1 else 0) =
            (if c0 ∈ SB then 1 else 0) + (if c1 ∈ SB then 1 else 0) := hs
      change 2 * (if c0 ∉ SA ∧ c1 ∉ SA then 1 else 0) +
        (if c0 ∈ SA ∧ c1 ∉ SA ∧ c0 ∈ SB then 1 else 0) +
        (if c1 ∈ SA ∧ c0 ∉ SA ∧ c1 ∈ SB then 1 else 0) ≤
        (if c0 ∉ SA then 1 else 0) + (if c1 ∉ SA then 1 else 0)
      by_cases a0 : c0 ∈ SA <;> by_cases a1 : c1 ∈ SA <;>
        by_cases b0 : c0 ∈ SB <;> by_cases b1 : c1 ∈ SB <;>
        simp_all
    dsimp [mm]
    omega
  have hpt_sign (s : Fin g) :
      ((-1 : ℝ) ^ (mm s)) =
        (if (⟨2 * s.1, by omega⟩ : Fin (2 * g)) ∉ SA ∧
            (⟨2 * s.1 + 1, by omega⟩ : Fin (2 * g)) ∈ SA then (-1 : ℝ) else 1) *
        (if (⟨2 * s.1, by omega⟩ : Fin (2 * g)) ∉ SB ∧
            (⟨2 * s.1 + 1, by omega⟩ : Fin (2 * g)) ∈ SB then (-1 : ℝ) else 1) := by
    have hs := hsite s
    let c0 : Fin (2 * g) := ⟨2 * s.1, by omega⟩
    let c1 : Fin (2 * g) := ⟨2 * s.1 + 1, by omega⟩
    have hcnt :
        (if c0 ∈ SA then 1 else 0) + (if c1 ∈ SA then 1 else 0) =
          (if c0 ∈ SB then 1 else 0) + (if c1 ∈ SB then 1 else 0) := hs
    have hmm_val :
        mm s =
          ((if c0 ∉ SA then 1 else 0) + (if c1 ∉ SA then 1 else 0)) -
            (2 * (if c0 ∉ SA ∧ c1 ∉ SA then 1 else 0) +
              (if c0 ∈ SA ∧ c1 ∉ SA ∧ c0 ∈ SB then 1 else 0) +
              (if c1 ∈ SA ∧ c0 ∉ SA ∧ c1 ∈ SB then 1 else 0)) := by
      dsimp only [mm, codeSiteCount, doubleSiteFinset, n00SiteFinset, n11SiteFinset, complFinset]
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter]
      rfl
    rw [hmm_val]
    change ((-1 : ℝ) ^ _) =
      (if c0 ∉ SA ∧ c1 ∈ SA then (-1 : ℝ) else 1) *
        (if c0 ∉ SB ∧ c1 ∈ SB then (-1 : ℝ) else 1)
    by_cases a0 : c0 ∈ SA <;> by_cases a1 : c1 ∈ SA <;>
      by_cases b0 : c0 ∈ SB <;> by_cases b1 : c1 ∈ SB <;>
      simp_all
  have hsum := congrArg (fun f : Fin g → ℕ => ∑ s : Fin g, f s) (funext hpt_add)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, smul_eq_mul, mul_one, sum_codeSiteCount_eq_card] at hsum
  have hcard_c : (complFinset g SA).card = k := by
    rw [complFinset_card, hSA]; omega
  rw [hcard_c] at hsum
  have hexp :
      k - 2 * (doubleSiteFinset g (complFinset g SA)).card -
        (n00SiteFinset g SA SB).card - (n11SiteFinset g SA SB).card =
      ∑ s : Fin g, mm s := by omega
  rw [hexp, ← Finset.prod_pow_eq_pow_sum]
  unfold complSign
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun s _ => hpt_sign s

/-- Subsets of `Fin (2 * g)` of prescribed cardinality `m`. -/
abbrev CardSub (g m : ℕ) := {S : Finset (Fin (2 * g)) // S.card = m}

/-- Complement equivalence `CardSub g (2 * g - k) ≃ CardSub g k` for `k ≤ g`. -/
def complCardEquiv {g k : ℕ} (hkg : k ≤ g) : CardSub g (2 * g - k) ≃ CardSub g k where
  toFun SA := ⟨complFinset g SA.1, by rw [complFinset_card, SA.2]; omega⟩
  invFun E := ⟨complFinset g E.1, by rw [complFinset_card, E.2]⟩
  left_inv SA := Subtype.ext (complFinset_complFinset SA.1)
  right_inv E := Subtype.ext (complFinset_complFinset E.1)

private theorem iterPairContraction_alphaStar_linear
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    (g k : ℕ) (x y : Fin (2 * g - k) → (Fin 2 → V)) :
    iterPairContraction (2 * g - k) x y
      ((torusDeRhamEquiv (powerLattice L 2) (2 * (2 * g - k))).symm (alphaStar L R g k)) =
    (alphaCoeff1 g k : ℂ) *
        iterPairContraction (2 * g - k) x y
          ((torusDeRhamEquiv (powerLattice L 2) (2 * (2 * g - k))).symm
            (canMonomial L R (2 * g - k) (g - k + 1) (g - 1))) +
      (alphaCoeff2 g k : ℂ) *
        iterPairContraction (2 * g - k) x y
          ((torusDeRhamEquiv (powerLattice L 2) (2 * (2 * g - k))).symm
            (canMonomial L R (2 * g - k) (g - k + 2) (g - 2))) +
      (alphaCoeff3 g k : ℂ) *
        iterPairContraction (2 * g - k) x y
          ((torusDeRhamEquiv (powerLattice L 2) (2 * (2 * g - k))).symm
            (canMonomial L R (2 * g - k) (g - k + 3) (g - 3))) +
      (alphaCoeff4 g k : ℂ) *
        iterPairContraction (2 * g - k) x y
          ((torusDeRhamEquiv (powerLattice L 2) (2 * (2 * g - k))).symm
            (canMonomial L R (2 * g - k) (g - k + 1) (g - 3))) := by
  unfold alphaStar
  simp only [map_add, LinearEquiv.map_smul, iterPairContraction_add, iterPairContraction_csmul]

private theorem iterPairContraction_betaStar4_linear
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    (k : ℕ) (x y : Fin k → (Fin 2 → V)) :
    iterPairContraction k x y
      ((torusDeRhamEquiv (powerLattice L 2) (2 * k)).symm (betaStar4 L R k)) =
    iterPairContraction k x y
        ((torusDeRhamEquiv (powerLattice L 2) (2 * k)).symm (canMonomial L R k (k - 1) 1)) +
      ((2 : ℝ) : ℂ) *
        iterPairContraction k x y
          ((torusDeRhamEquiv (powerLattice L 2) (2 * k)).symm (canMonomial L R k (k - 2) 2)) +
      iterPairContraction k x y
        ((torusDeRhamEquiv (powerLattice L 2) (2 * k)).symm (canMonomial L R k (k - 3) 3)) -
      iterPairContraction k x y
        ((torusDeRhamEquiv (powerLattice L 2) (2 * k)).symm (canMonomial L R k (k - 3) 1)) := by
  unfold betaStar4
  have hsub_eq (a b : TorusDeRhamCohomology (powerLattice L 2) (2 * k)) :
      a - b = a + ((-1 : ℂ)) • b := by simp [sub_eq_add_neg]
  rw [hsub_eq]
  simp only [map_add, LinearEquiv.map_smul, iterPairContraction_add, iterPairContraction_csmul,
    neg_one_mul, ← sub_eq_add_neg]

private theorem iterPairContraction_alphaStar_aligned
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g k : ℕ} (hk3 : 3 ≤ k) (hkg_lt : k < g) (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u)
    (dA : ℕ) (SA SB : Finset (Fin (2 * g))) (hSA : SA.card = 2 * g - k) (hSB : SB.card = 2 * g - k)
    (hsite : ∀ s : Fin g, codeSiteCount g SA s = codeSiteCount g SB s)
    (hdA : (doubleSiteFinset g SA).card = dA) :
    iterPairContraction (2 * g - k)
      (fun r => vecOfCode u (SA.orderEmbOfFin hSA r))
      (fun r => vecOfCode u (SB.orderEmbOfFin hSB r))
      ((torusDeRhamEquiv (powerLattice L 2) (2 * (2 * g - k))).symm (alphaStar L R g k)) =
    (fAlphaStar g k dA (n00SiteFinset g SA SB).card (n11SiteFinset g SA SB).card : ℂ) := by
  rw [iterPairContraction_alphaStar_linear L R g k,
    iterPairContraction_canMonomial_aligned L R hB u hu dA (2 * g - k)
      (g - k + 1) (g - 1) (by omega) SA SB hSA hSB hsite hdA,
    iterPairContraction_canMonomial_aligned L R hB u hu dA (2 * g - k)
      (g - k + 2) (g - 2) (by omega) SA SB hSA hSB hsite hdA,
    iterPairContraction_canMonomial_aligned L R hB u hu dA (2 * g - k)
      (g - k + 3) (g - 3) (by omega) SA SB hSA hSB hsite hdA,
    iterPairContraction_canMonomial_aligned L R hB u hu dA (2 * g - k)
      (g - k + 1) (g - 3) (by omega) SA SB hSA hSB hsite hdA]
  unfold fAlphaStar
  push_cast
  ring

private theorem iterPairContraction_betaStar4_aligned
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g k : ℕ} (hk3 : 3 ≤ k) (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u)
    (t : ℕ) (SA SB : Finset (Fin (2 * g))) (hSA : SA.card = k) (hSB : SB.card = k)
    (hsite : ∀ s : Fin g, codeSiteCount g SA s = codeSiteCount g SB s)
    (ht : (doubleSiteFinset g SA).card = t) :
    iterPairContraction k
      (fun r => vecOfCode u (SA.orderEmbOfFin hSA r))
      (fun r => vecOfCode u (SB.orderEmbOfFin hSB r))
      ((torusDeRhamEquiv (powerLattice L 2) (2 * k)).symm (betaStar4 L R k)) =
    (fBeta4 k t (n00SiteFinset g SA SB).card (n11SiteFinset g SA SB).card : ℂ) := by
  rw [iterPairContraction_betaStar4_linear L R k,
    iterPairContraction_canMonomial_aligned L R hB u hu t k
      (k - 1) 1 (by omega) SA SB hSA hSB hsite ht,
    iterPairContraction_canMonomial_aligned L R hB u hu t k
      (k - 2) 2 (by omega) SA SB hSA hSB hsite ht,
    iterPairContraction_canMonomial_aligned L R hB u hu t k
      (k - 3) 3 (by omega) SA SB hSA hSB hsite ht,
    iterPairContraction_canMonomial_aligned L R hB u hu t k
      (k - 3) 1 (by omega) SA SB hSA hSB hsite ht]
  unfold fBeta4
  push_cast
  ring

private theorem iterPairContraction_alphaStar_of_siteCount_ne
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g k : ℕ} (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u)
    (SA SB : Finset (Fin (2 * g))) (hSA : SA.card = 2 * g - k) (hSB : SB.card = 2 * g - k)
    (hne : ∃ s : Fin g, codeSiteCount g SA s ≠ codeSiteCount g SB s) :
    iterPairContraction (2 * g - k)
      (fun r => vecOfCode u (SA.orderEmbOfFin hSA r))
      (fun r => vecOfCode u (SB.orderEmbOfFin hSB r))
      ((torusDeRhamEquiv (powerLattice L 2) (2 * (2 * g - k))).symm (alphaStar L R g k)) = 0 := by
  rw [iterPairContraction_alphaStar_linear L R g k,
    iterPairContraction_canMonomial_of_siteCount_ne L R hB u hu (g - k + 1) (g - 1) SA SB hSA hSB hne,
    iterPairContraction_canMonomial_of_siteCount_ne L R hB u hu (g - k + 2) (g - 2) SA SB hSA hSB hne,
    iterPairContraction_canMonomial_of_siteCount_ne L R hB u hu (g - k + 3) (g - 3) SA SB hSA hSB hne,
    iterPairContraction_canMonomial_of_siteCount_ne L R hB u hu (g - k + 1) (g - 3) SA SB hSA hSB hne]
  simp only [mul_zero, add_zero]

private theorem iterPairContraction_betaStar4_of_siteCount_ne
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g k : ℕ} (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u)
    (SA SB : Finset (Fin (2 * g))) (hSA : SA.card = k) (hSB : SB.card = k)
    (hne : ∃ s : Fin g, codeSiteCount g SA s ≠ codeSiteCount g SB s) :
    iterPairContraction k
      (fun r => vecOfCode u (SA.orderEmbOfFin hSA r))
      (fun r => vecOfCode u (SB.orderEmbOfFin hSB r))
      ((torusDeRhamEquiv (powerLattice L 2) (2 * k)).symm (betaStar4 L R k)) = 0 := by
  rw [iterPairContraction_betaStar4_linear L R k,
    iterPairContraction_canMonomial_of_siteCount_ne L R hB u hu (k - 1) 1 SA SB hSA hSB hne,
    iterPairContraction_canMonomial_of_siteCount_ne L R hB u hu (k - 2) 2 SA SB hSA hSB hne,
    iterPairContraction_canMonomial_of_siteCount_ne L R hB u hu (k - 3) 3 SA SB hSA hSB hne,
    iterPairContraction_canMonomial_of_siteCount_ne L R hB u hu (k - 3) 1 SA SB hSA hSB hne]
  simp only [mul_zero, add_zero, sub_zero]

private theorem iterPairContraction_alphaStar_cardSub_eq
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g k : ℕ} (hk3 : 3 ≤ k) (hkg_lt : k < g) (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u)
    (SA SB : CardSub g (2 * g - k)) :
    iterPairContraction (2 * g - k)
      (fun r => vecOfCode u (SA.1.orderEmbOfFin SA.2 r))
      (fun r => vecOfCode u (SB.1.orderEmbOfFin SB.2 r))
      ((torusDeRhamEquiv (powerLattice L 2) (2 * (2 * g - k))).symm (alphaStar L R g k)) =
    (((complSign g SA.1 * complSign g SB.1) / (Nat.factorial (k - 3) : ℝ) : ℝ) : ℂ) *
      iterPairContraction k
        (fun r => vecOfCode u
          ((complCardEquiv (Nat.le_of_lt hkg_lt) SA).1.orderEmbOfFin
            (complCardEquiv (Nat.le_of_lt hkg_lt) SA).2 r))
        (fun r => vecOfCode u
          ((complCardEquiv (Nat.le_of_lt hkg_lt) SB).1.orderEmbOfFin
            (complCardEquiv (Nat.le_of_lt hkg_lt) SB).2 r))
        ((torusDeRhamEquiv (powerLattice L 2) (2 * k)).symm (betaStar4 L R k)) := by
  have hkg : k ≤ g := Nat.le_of_lt hkg_lt
  let E₁ := complCardEquiv hkg SA
  let E₂ := complCardEquiv hkg SB
  change iterPairContraction (2 * g - k)
      (fun r => vecOfCode u (SA.1.orderEmbOfFin SA.2 r))
      (fun r => vecOfCode u (SB.1.orderEmbOfFin SB.2 r))
      ((torusDeRhamEquiv (powerLattice L 2) (2 * (2 * g - k))).symm (alphaStar L R g k)) =
    (((complSign g SA.1 * complSign g SB.1) / (Nat.factorial (k - 3) : ℝ) : ℝ) : ℂ) *
      iterPairContraction k
        (fun r => vecOfCode u (E₁.1.orderEmbOfFin E₁.2 r))
        (fun r => vecOfCode u (E₂.1.orderEmbOfFin E₂.2 r))
        ((torusDeRhamEquiv (powerLattice L 2) (2 * k)).symm (betaStar4 L R k))
  by_cases hsite : ∀ s : Fin g, codeSiteCount g SA.1 s = codeSiteCount g SB.1 s
  · have hsite_c (s : Fin g) : codeSiteCount g E₁.1 s = codeSiteCount g E₂.1 s := by
      have h1 := codeSiteCount_complFinset SA.1 s
      have h2 := codeSiteCount_complFinset SB.1 s
      have hs := hsite s
      dsimp [E₁, E₂, complCardEquiv]
      omega
    let t := (doubleSiteFinset g E₁.1).card
    have hdA : (doubleSiteFinset g SA.1).card = g - k + t :=
      doubleSite_card_compl_rel hkg SA.1 SA.2
    rw [iterPairContraction_alphaStar_aligned L R hk3 hkg_lt hB u hu (g - k + t)
        SA.1 SB.1 SA.2 SB.2 hsite hdA,
      iterPairContraction_betaStar4_aligned L R hk3 hB u hu t
        E₁.1 E₂.1 E₁.2 E₂.2 hsite_c rfl]
    have hn00_c : n00SiteFinset g E₁.1 E₂.1 = n11SiteFinset g SA.1 SB.1 :=
      n00SiteFinset_complFinset SA.1 SB.1 hsite
    have hn11_c : n11SiteFinset g E₁.1 E₂.1 = n00SiteFinset g SA.1 SB.1 :=
      n11SiteFinset_complFinset SA.1 SB.1 hsite
    rw [hn00_c, hn11_c]
    have hsz_c :
        2 * t + (n11SiteFinset g SA.1 SB.1).card + (n00SiteFinset g SA.1 SB.1).card ≤ k := by
      have hle := two_mul_double_add_n00_add_n11_le_card E₁.1 E₂.1
      rw [E₁.2, hn00_c, hn11_c] at hle
      exact hle
    have hdual := fAlphaStar_eq_signed_fBeta4 hk3 hkg_lt t
      (n00SiteFinset g SA.1 SB.1).card (n11SiteFinset g SA.1 SB.1).card (by omega)
    have hsign := complSign_mul_eq_pow hkg SA.1 SB.1 SA.2 hsite
    have hE1_val : E₁.1 = complFinset g SA.1 := rfl
    have hreal_eq :
        fAlphaStar g k (g - k + t) (n00SiteFinset g SA.1 SB.1).card
          (n11SiteFinset g SA.1 SB.1).card =
        ((complSign g SA.1 * complSign g SB.1) / (Nat.factorial (k - 3) : ℝ)) *
          fBeta4 k t (n11SiteFinset g SA.1 SB.1).card (n00SiteFinset g SA.1 SB.1).card := by
      rw [hdual]
      dsimp only [t]
      rw [hE1_val, hsign]
      ring
    rw [hreal_eq, Complex.ofReal_mul]
  · push Not at hsite
    obtain ⟨s₀, hs₀⟩ := hsite
    have hne_c : ∃ s : Fin g, codeSiteCount g E₁.1 s ≠ codeSiteCount g E₂.1 s := by
      refine ⟨s₀, ?_⟩
      have h1 := codeSiteCount_complFinset SA.1 s₀
      have h2 := codeSiteCount_complFinset SB.1 s₀
      dsimp [E₁, E₂, complCardEquiv]
      omega
    rw [iterPairContraction_alphaStar_of_siteCount_ne L R hB u hu SA.1 SB.1 SA.2 SB.2 ⟨s₀, hs₀⟩,
      iterPairContraction_betaStar4_of_siteCount_ne L R hB u hu E₁.1 E₂.1 E₁.2 E₂.2 hne_c,
      mul_zero]

/-- Coordinate of `z : Fin 2 → V` along `vecOfCode u c`. -/
def codeCoord {g : ℕ} (u : Module.Basis (Fin g) ℂ V) (z : Fin 2 → V) (c : Fin (2 * g)) : ℂ :=
  u.coord ((sitePairEquiv g).symm c).2 (z ((sitePairEquiv g).symm c).1)

/-- `m × m` minor of `x : Fin m → (Fin 2 → V)` on `S : CardSub g m`. -/
def detSubCode {g m : ℕ} (u : Module.Basis (Fin g) ℂ V)
    (x : Fin m → (Fin 2 → V)) (S : CardSub g m) : ℂ :=
  ∑ σ : Equiv.Perm (Fin m),
    ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ∏ j : Fin m, codeCoord u (x j) (S.1.orderEmbOfFin S.2 (σ j))

omit [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] in
private theorem eq_sum_powerBasisVec' {g e : ℕ} (u : Module.Basis (Fin g) ℂ V) (z : Fin e → V) :
    z = ∑ a : Fin e × Fin g, u.coord a.2 (z a.1) • powerBasisVec u a := by
  ext p
  simp only [Finset.sum_apply, Pi.smul_apply, powerBasisVec]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single p]
  · simp only [Pi.single_eq_same]
    exact (u.sum_repr (z p)).symm
  · intro q _ hqp
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [Pi.single_eq_of_ne (Ne.symm hqp), smul_zero]
  · simp

omit [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] in
private theorem det_linear_expand_powerBasis' {g e m : ℕ}
    (u : Module.Basis (Fin g) ℂ V) (φ : Fin m → ((Fin e → V) →L[ℂ] ℂ))
    (y : Fin m → (Fin e → V)) :
    Matrix.det (fun i j : Fin m => φ i (y j)) =
      ∑ B : Fin m → Fin e × Fin g,
        (∏ j : Fin m, u.coord (B j).2 (y j (B j).1)) *
          Matrix.det (fun i j : Fin m => φ i (powerBasisVec u (B j))) := by
  have hcol (i j : Fin m) :
      φ i (y j) =
        ∑ a : Fin e × Fin g, u.coord a.2 (y j a.1) * φ i (powerBasisVec u a) := by
    conv_lhs => rw [eq_sum_powerBasisVec' u (y j)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => by rw [φ i |>.map_smul, smul_eq_mul]
  let M : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j : Fin m => φ i (y j)
  let MB (B : Fin m → Fin e × Fin g) : Matrix (Fin m) (Fin m) ℂ :=
    Matrix.of fun i j : Fin m => φ i (powerBasisVec u (B j))
  change M.det = ∑ B : Fin m → Fin e × Fin g,
    (∏ j : Fin m, u.coord (B j).2 (y j (B j).1)) * (MB B).det
  rw [Matrix.det_apply']
  conv_rhs =>
    arg 2; ext B
    rw [Matrix.det_apply']
  have hterm (σ : Equiv.Perm (Fin m)) :
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ j : Fin m, M (σ j) j) =
        ∑ B : Fin m → Fin e × Fin g,
          (∏ j : Fin m, u.coord (B j).2 (y j (B j).1)) *
            (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ j : Fin m, MB B (σ j) j) := by
    have hprodL :
        (∏ j : Fin m, M (σ j) j) =
          ∏ j : Fin m, ∑ a : Fin e × Fin g,
            u.coord a.2 (y j a.1) * φ (σ j) (powerBasisVec u a) :=
      Finset.prod_congr rfl fun j _ => hcol (σ j) j
    rw [hprodL, Fintype.prod_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    have hprodR :
        (∏ j : Fin m, MB B (σ j) j) =
          ∏ j : Fin m, φ (σ j) (powerBasisVec u (B j)) :=
      Finset.prod_congr rfl fun j _ => rfl
    rw [hprodR, Finset.prod_mul_distrib]
    ring
  rw [Finset.sum_congr rfl fun σ _ => hterm σ, Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ => (Finset.mul_sum _ _ _).symm

private theorem iterPairContraction_expand_powerBasis'
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    {g m : ℕ} (u : Module.Basis (Fin g) ℂ V)
    {γ : TorusDeRhamCohomology (powerLattice L 2) (2 * m)}
    (hγ : γ ∈ biWedgeSpan (powerLattice L 2) m)
    (x y : Fin m → (Fin 2 → V)) :
    iterPairContraction m x y ((torusDeRhamEquiv (powerLattice L 2) (2 * m)).symm γ) =
      ∑ A : Fin m → Fin 2 × Fin g, ∑ B : Fin m → Fin 2 × Fin g,
        (∏ j : Fin m, starRingEnd ℂ (u.coord (A j).2 (x j (A j).1))) *
          (∏ j : Fin m, u.coord (B j).2 (y j (B j).1)) *
          iterPairContraction m (fun j => powerBasisVec u (A j))
            (fun j => powerBasisVec u (B j))
            ((torusDeRhamEquiv (powerLattice L 2) (2 * m)).symm γ) := by
  revert x y
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hγ
  · rintro _ ⟨φ, ψ, rfl⟩ x y
    rw [LinearEquiv.symm_apply_apply, iterPairContraction_biWedge,
      det_linear_expand_powerBasis' u ψ x, det_linear_expand_powerBasis' u φ y,
      map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [iterPairContraction_biWedge, map_mul, map_prod]
    ring
  · intro x y; simp [map_zero, iterPairContraction_zero]
  · intro γ₁ γ₂ _ _ h₁ h₂ x y
    rw [map_add, iterPairContraction_add, h₁ x y, h₂ x y, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun B _ => by rw [iterPairContraction_add]; ring
  · intro c γ₀ _ h₀ x y
    simp only [LinearEquiv.map_smul, iterPairContraction_csmul]
    rw [h₀ x y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => by ring

private theorem iterPairContraction_expand_vecOfCode
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    {g m : ℕ} (u : Module.Basis (Fin g) ℂ V)
    {γ : TorusDeRhamCohomology (powerLattice L 2) (2 * m)}
    (hγ : γ ∈ biWedgeSpan (powerLattice L 2) m)
    (x y : Fin m → (Fin 2 → V)) :
    iterPairContraction m x y ((torusDeRhamEquiv (powerLattice L 2) (2 * m)).symm γ) =
      ∑ cA : Fin m → Fin (2 * g), ∑ cB : Fin m → Fin (2 * g),
        (∏ j : Fin m, starRingEnd ℂ (codeCoord u (x j) (cA j))) *
          (∏ j : Fin m, codeCoord u (y j) (cB j)) *
          iterPairContraction m (fun j => vecOfCode u (cA j)) (fun j => vecOfCode u (cB j))
            ((torusDeRhamEquiv (powerLattice L 2) (2 * m)).symm γ) := by
  rw [iterPairContraction_expand_powerBasis' L u hγ x y]
  let eqv : (Fin m → Fin 2 × Fin g) ≃ (Fin m → Fin (2 * g)) :=
    Equiv.piCongrRight fun _ => sitePairEquiv g
  have hcoord (z : Fin 2 → V) (a : Fin 2 × Fin g) :
      u.coord a.2 (z a.1) = codeCoord u z (sitePairEquiv g a) := by
    unfold codeCoord
    rw [(sitePairEquiv g).symm_apply_apply a]
  rw [← Equiv.sum_comp eqv]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [← Equiv.sum_comp eqv]
  refine Finset.sum_congr rfl fun B _ => ?_
  have hvecA : (fun j => vecOfCode u (eqv A j)) = fun j => powerBasisVec u (A j) := by
    funext j; exact vecOfCode_sitePairEquiv u (A j)
  have hvecB : (fun j => vecOfCode u (eqv B j)) = fun j => powerBasisVec u (B j) := by
    funext j; exact vecOfCode_sitePairEquiv u (B j)
  have hcA : (∏ j : Fin m, starRingEnd ℂ (u.coord (A j).2 (x j (A j).1))) =
      ∏ j : Fin m, starRingEnd ℂ (codeCoord u (x j) (eqv A j)) :=
    Finset.prod_congr rfl fun j _ => congrArg (starRingEnd ℂ) (hcoord (x j) (A j))
  have hcB : (∏ j : Fin m, u.coord (B j).2 (y j (B j).1)) =
      ∏ j : Fin m, codeCoord u (y j) (eqv B j) :=
    Finset.prod_congr rfl fun j _ => hcoord (y j) (B j)
  rw [hvecA, hvecB, hcA, hcB]

private theorem sum_inj_code_eq_cardSub {g m : ℕ} {M₀ : Type*} [AddCommMonoid M₀]
    (F : (Fin m → Fin (2 * g)) → M₀)
    (hzero : ∀ c : Fin m → Fin (2 * g), ¬Function.Injective c → F c = 0) :
    (∑ c : Fin m → Fin (2 * g), F c) =
      ∑ S : CardSub g m, ∑ σ : Equiv.Perm (Fin m),
        F (fun j => S.1.orderEmbOfFin S.2 (σ j)) := by
  let injSet : Finset (Fin m → Fin (2 * g)) :=
    Finset.univ.filter fun c : Fin m → Fin (2 * g) => Function.Injective c
  have hfilt : (∑ c : Fin m → Fin (2 * g), F c) = ∑ c ∈ injSet, F c := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun c _ hnot => ?_
    have hni : ¬Function.Injective c := fun hi =>
      hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hi⟩)
    exact hzero c hni
  rw [hfilt]
  let imgOf (c : Fin m → Fin (2 * g)) : Finset (Fin (2 * g)) := Finset.univ.image c
  have hmaps : ∀ c ∈ injSet, imgOf c ∈ (Finset.univ : Finset (Fin (2 * g))).powersetCard m := by
    intro c hc
    have hinj : Function.Injective c := (Finset.mem_filter.mp hc).2
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hcardSub_img :
      (Finset.univ : Finset (CardSub g m)).image Subtype.val =
        (Finset.univ : Finset (Fin (2 * g))).powersetCard m := by
    ext S
    simp [CardSub, Finset.mem_powersetCard]
  rw [← hcardSub_img, Finset.sum_image fun _ _ _ _ h => Subtype.ext h]
  refine Finset.sum_congr rfl fun S _ => ?_
  let emb := S.1.orderEmbOfFin S.2
  have hemb_img : Finset.univ.image emb = S.1 := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.orderEmbOfFin_mem S.1 S.2 j
    · rw [Finset.card_image_of_injective _ emb.injective, Finset.card_univ, Fintype.card_fin, S.2]
  let permCode (σ : Equiv.Perm (Fin m)) : Fin m → Fin (2 * g) := fun j => emb (σ j)
  have hperm_inj : Function.Injective permCode := by
    intro σ₁ σ₂ hEq
    exact Equiv.ext fun j => emb.injective (congrFun hEq j)
  have hfiber_eq :
      injSet.filter (fun c => imgOf c = S.1) = Finset.univ.image permCode := by
    ext c
    simp only [Finset.mem_filter, injSet, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hinj, himg⟩
      have hmem (j : Fin m) : ∃ i : Fin m, emb i = c j := by
        have hcj : c j ∈ Finset.univ.image emb := by
          rw [hemb_img, ← himg]
          exact Finset.mem_image_of_mem c (Finset.mem_univ j)
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hcj
        exact ⟨i, hi⟩
      let f (j : Fin m) : Fin m := Classical.choose (hmem j)
      have hf (j : Fin m) : emb (f j) = c j := Classical.choose_spec (hmem j)
      have hf_inj : Function.Injective f := by
        intro j₁ j₂ hfj
        have hcj : c j₁ = c j₂ := by rw [← hf j₁, ← hf j₂, hfj]
        exact hinj hcj
      let σ : Equiv.Perm (Fin m) :=
        Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
      refine ⟨σ, ?_⟩
      funext j
      exact hf j
    · rintro ⟨σ, rfl⟩
      refine ⟨emb.injective.comp σ.injective, ?_⟩
      dsimp only [imgOf, permCode]
      rw [← hemb_img]
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨a, ha⟩ => ⟨σ a, ha⟩, fun ⟨b, hb⟩ => ⟨σ.symm b, by simpa using hb⟩⟩
  rw [hfiber_eq, Finset.sum_image fun _ _ _ _ h => hperm_inj h]

private theorem iterPairContraction_canMonomial_expand_cardSub
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g m : ℕ} (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V) (a b : ℕ)
    (x y : Fin m → (Fin 2 → V)) :
    iterPairContraction m x y
      ((torusDeRhamEquiv (powerLattice L 2) (2 * m)).symm (canMonomial L R m a b)) =
      ∑ SA : CardSub g m, ∑ SB : CardSub g m,
        starRingEnd ℂ (detSubCode u x SA) * detSubCode u y SB *
          iterPairContraction m
            (fun r => vecOfCode u (SA.1.orderEmbOfFin SA.2 r))
            (fun r => vecOfCode u (SB.1.orderEmbOfFin SB.2 r))
            ((torusDeRhamEquiv (powerLattice L 2) (2 * m)).symm (canMonomial L R m a b)) := by
  have hbw : canMonomial L R m a b ∈ biWedgeSpan (powerLattice L 2) m :=
    canonicalCycleSpace_subset_biWedgeSpan L R hB 2 m
      (canMonomial_mem_canonicalCycleSpace L R m a b)
  rw [iterPairContraction_expand_vecOfCode L u hbw x y]
  rw [sum_inj_code_eq_cardSub _ fun cA hni => by
    refine Finset.sum_eq_zero fun cB _ => ?_
    rw [iterPairContraction_canMonomial_of_not_injective_left L R hB u a b cA cB hni, mul_zero]]
  refine Finset.sum_congr rfl fun SA _ => ?_
  have hswap :
      (∑ σA : Equiv.Perm (Fin m), ∑ cB : Fin m → Fin (2 * g),
        (∏ j : Fin m, starRingEnd ℂ (codeCoord u (x j) (SA.1.orderEmbOfFin SA.2 (σA j)))) *
          (∏ j : Fin m, codeCoord u (y j) (cB j)) *
          iterPairContraction m
            (fun j => vecOfCode u (SA.1.orderEmbOfFin SA.2 (σA j)))
            (fun j => vecOfCode u (cB j))
            ((torusDeRhamEquiv (powerLattice L 2) (2 * m)).symm (canMonomial L R m a b))) =
      ∑ SB : CardSub g m, ∑ σA : Equiv.Perm (Fin m), ∑ σB : Equiv.Perm (Fin m),
        (∏ j : Fin m, starRingEnd ℂ (codeCoord u (x j) (SA.1.orderEmbOfFin SA.2 (σA j)))) *
          (∏ j : Fin m, codeCoord u (y j) (SB.1.orderEmbOfFin SB.2 (σB j))) *
          iterPairContraction m
            (fun j => vecOfCode u (SA.1.orderEmbOfFin SA.2 (σA j)))
            (fun j => vecOfCode u (SB.1.orderEmbOfFin SB.2 (σB j)))
            ((torusDeRhamEquiv (powerLattice L 2) (2 * m)).symm (canMonomial L R m a b)) := by
    have hinner (σA : Equiv.Perm (Fin m)) :
        (∑ cB : Fin m → Fin (2 * g),
          (∏ j : Fin m, starRingEnd ℂ (codeCoord u (x j) (SA.1.orderEmbOfFin SA.2 (σA j)))) *
            (∏ j : Fin m, codeCoord u (y j) (cB j)) *
            iterPairContraction m
              (fun j => vecOfCode u (SA.1.orderEmbOfFin SA.2 (σA j)))
              (fun j => vecOfCode u (cB j))
              ((torusDeRhamEquiv (powerLattice L 2) (2 * m)).symm (canMonomial L R m a b))) =
        ∑ SB : CardSub g m, ∑ σB : Equiv.Perm (Fin m),
          (∏ j : Fin m, starRingEnd ℂ (codeCoord u (x j) (SA.1.orderEmbOfFin SA.2 (σA j)))) *
            (∏ j : Fin m, codeCoord u (y j) (SB.1.orderEmbOfFin SB.2 (σB j))) *
            iterPairContraction m
              (fun j => vecOfCode u (SA.1.orderEmbOfFin SA.2 (σA j)))
              (fun j => vecOfCode u (SB.1.orderEmbOfFin SB.2 (σB j)))
              ((torusDeRhamEquiv (powerLattice L 2) (2 * m)).symm (canMonomial L R m a b)) := by
      refine sum_inj_code_eq_cardSub _ fun cB hni => ?_
      rw [iterPairContraction_canMonomial_of_not_injective_right L R hB u a b _ cB hni, mul_zero]
    rw [Finset.sum_congr rfl fun σA _ => hinner σA, Finset.sum_comm]
  rw [hswap]
  refine Finset.sum_congr rfl fun SB _ => ?_
  unfold detSubCode
  rw [map_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σA _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σB _ => ?_
  rw [iterPairContraction_canMonomial_perm_code L R hB u a b
    (SA.1.orderEmbOfFin SA.2) (SB.1.orderEmbOfFin SB.2) σA σB,
    map_mul, map_intCast, map_prod]
  ring

private theorem iterPairContraction_alphaStar_expand_cardSub
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g k : ℕ} (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V)
    (x₁ x₂ : Fin (2 * g - k) → (Fin 2 → V)) :
    iterPairContraction (2 * g - k) x₁ x₂
      ((torusDeRhamEquiv (powerLattice L 2) (2 * (2 * g - k))).symm (alphaStar L R g k)) =
    ∑ SA : CardSub g (2 * g - k), ∑ SB : CardSub g (2 * g - k),
      starRingEnd ℂ (detSubCode u x₁ SA) * detSubCode u x₂ SB *
        iterPairContraction (2 * g - k)
          (fun r => vecOfCode u (SA.1.orderEmbOfFin SA.2 r))
          (fun r => vecOfCode u (SB.1.orderEmbOfFin SB.2 r))
          ((torusDeRhamEquiv (powerLattice L 2) (2 * (2 * g - k))).symm (alphaStar L R g k)) := by
  rw [iterPairContraction_alphaStar_linear L R g k x₁ x₂,
    iterPairContraction_canMonomial_expand_cardSub L R hB u (g - k + 1) (g - 1) x₁ x₂,
    iterPairContraction_canMonomial_expand_cardSub L R hB u (g - k + 2) (g - 2) x₁ x₂,
    iterPairContraction_canMonomial_expand_cardSub L R hB u (g - k + 3) (g - 3) x₁ x₂,
    iterPairContraction_canMonomial_expand_cardSub L R hB u (g - k + 1) (g - 3) x₁ x₂]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun SA _ => ?_
  refine Finset.sum_congr rfl fun SB _ => ?_
  rw [iterPairContraction_alphaStar_linear L R g k]
  ring

private theorem quadForm_transfer_abstract {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]
    (eqv : ι ≃ α) (cpl : α ≃ β)
    {N : ℕ} (c : Fin N → ℂ) (D : Fin N → α → ℂ)
    (s : α → ℝ) (κ : ℝ)
    (IA : α → α → ℂ) (IB : β → β → ℂ)
    (hI : ∀ a₁ a₂ : α, IA a₁ a₂ = (((s a₁ * s a₂) / κ : ℝ) : ℂ) * IB (cpl a₁) (cpl a₂)) :
    (∑ r₁ : Fin N, ∑ r₂ : Fin N,
      starRingEnd ℂ (c r₁) * c r₂ *
        ∑ a₁ : α, ∑ a₂ : α,
          starRingEnd ℂ (D r₁ a₁) * D r₂ a₂ * IA a₁ a₂) =
    (κ⁻¹ : ℂ) *
      ∑ i₁ : ι, ∑ i₂ : ι,
        starRingEnd ℂ ((s (eqv i₁) : ℂ) * ∑ r : Fin N, c r * D r (eqv i₁)) *
          ((s (eqv i₂) : ℂ) * ∑ r : Fin N, c r * D r (eqv i₂)) *
          IB (cpl (eqv i₁)) (cpl (eqv i₂)) := by
  have hL :
      (∑ r₁ : Fin N, ∑ r₂ : Fin N,
        starRingEnd ℂ (c r₁) * c r₂ *
          ∑ a₁ : α, ∑ a₂ : α,
            starRingEnd ℂ (D r₁ a₁) * D r₂ a₂ * IA a₁ a₂) =
      ∑ a₁ : α, ∑ a₂ : α,
        (∑ r₁ : Fin N, starRingEnd ℂ (c r₁) * starRingEnd ℂ (D r₁ a₁)) *
          (∑ r₂ : Fin N, c r₂ * D r₂ a₂) * IA a₁ a₂ := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    trans (∑ r₂ : Fin N, ∑ a₁ : α, ∑ a₂ : α, ∑ r₁ : Fin N,
      starRingEnd ℂ (c r₁) * c r₂ *
        (starRingEnd ℂ (D r₁ a₁) * D r₂ a₂ * IA a₁ a₂))
    · refine Finset.sum_congr rfl fun r₂ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r₂ _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r₁ _ => by ring
  rw [hL, ← Equiv.sum_comp eqv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i₁ _ => ?_
  rw [← Equiv.sum_comp eqv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i₂ _ => ?_
  rw [hI (eqv i₁) (eqv i₂), map_mul, Complex.conj_ofReal, map_sum]
  have hconj_sum :
      (∑ r₁ : Fin N, (starRingEnd ℂ) (c r₁ * D r₁ (eqv i₁))) =
        ∑ r₁ : Fin N, (starRingEnd ℂ) (c r₁) * (starRingEnd ℂ) (D r₁ (eqv i₁)) :=
    Finset.sum_congr rfl fun r₁ _ => map_mul _ _ _
  rw [hconj_sum]
  push_cast
  ring

theorem alphaStar_mem_semiCanonical
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g k : ℕ} (hk3 : 3 ≤ k) (hkg_lt : k < g) (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u) :
    alphaStar L R g k ∈ SemiCanonicalCone L R 2 (2 * g - k) := by
  have hkg : k ≤ g := Nat.le_of_lt hkg_lt
  have hcan := alphaStar_mem_canonicalCycleSpace L R g k
  refine ⟨⟨canonicalCycle_isRealHodgeType L R hB hcan, fun N c x => ?_⟩, hcan⟩
  let M := Fintype.card (CardSub g k)
  let eK : Fin M ≃ CardSub g k := (Fintype.equivFin (CardSub g k)).symm
  let eqvM : Fin M ≃ CardSub g (2 * g - k) := eK.trans (complCardEquiv hkg).symm
  let IA (SA SB : CardSub g (2 * g - k)) : ℂ :=
    iterPairContraction (2 * g - k)
      (fun r => vecOfCode u (SA.1.orderEmbOfFin SA.2 r))
      (fun r => vecOfCode u (SB.1.orderEmbOfFin SB.2 r))
      ((torusDeRhamEquiv (powerLattice L 2) (2 * (2 * g - k))).symm (alphaStar L R g k))
  let IB (E₁ E₂ : CardSub g k) : ℂ :=
    iterPairContraction k
      (fun r => vecOfCode u (E₁.1.orderEmbOfFin E₁.2 r))
      (fun r => vecOfCode u (E₂.1.orderEmbOfFin E₂.2 r))
      ((torusDeRhamEquiv (powerLattice L 2) (2 * k)).symm (betaStar4 L R k))
  let y' (idx : Fin M) : Fin k → (Fin 2 → V) :=
    fun r => vecOfCode u ((eK idx).1.orderEmbOfFin (eK idx).2 r)
  let c' (idx : Fin M) : ℂ :=
    (complSign g (eqvM idx).1 : ℂ) * ∑ r : Fin N, c r * detSubCode u (x r) (eqvM idx)
  have hbeta_semi := (betaStar4_mem_semiCanonical L R hk3 hkg hB u hu).1.2 M c' y'
  have hexp_sum :
      (∑ r₁ : Fin N, ∑ r₂ : Fin N,
        starRingEnd ℂ (c r₁) * c r₂ *
          iterPairContraction (2 * g - k) (x r₁) (x r₂)
            ((torusDeRhamEquiv (powerLattice L 2) (2 * (2 * g - k))).symm (alphaStar L R g k))) =
      ∑ r₁ : Fin N, ∑ r₂ : Fin N,
        starRingEnd ℂ (c r₁) * c r₂ *
          ∑ SA : CardSub g (2 * g - k), ∑ SB : CardSub g (2 * g - k),
            starRingEnd ℂ (detSubCode u (x r₁) SA) * detSubCode u (x r₂) SB * IA SA SB :=
    Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => by
      rw [iterPairContraction_alphaStar_expand_cardSub L R hB u (x r₁) (x r₂)]
  have htr := quadForm_transfer_abstract eqvM (complCardEquiv hkg) c
    (fun r SA => detSubCode u (x r) SA) (fun SA => complSign g SA.1)
    (Nat.factorial (k - 3) : ℝ) IA IB
    (fun SA SB => iterPairContraction_alphaStar_cardSub_eq L R hk3 hkg_lt hB u hu SA SB)
  have hIB_eq :
      (∑ i₁ : Fin M, ∑ i₂ : Fin M,
        starRingEnd ℂ ((complSign g (eqvM i₁).1 : ℂ) * ∑ r : Fin N, c r * detSubCode u (x r) (eqvM i₁)) *
          ((complSign g (eqvM i₂).1 : ℂ) * ∑ r : Fin N, c r * detSubCode u (x r) (eqvM i₂)) *
          IB (complCardEquiv hkg (eqvM i₁)) (complCardEquiv hkg (eqvM i₂))) =
      ∑ i₁ : Fin M, ∑ i₂ : Fin M,
        starRingEnd ℂ (c' i₁) * c' i₂ *
          iterPairContraction k (y' i₁) (y' i₂)
            ((torusDeRhamEquiv (powerLattice L 2) (2 * k)).symm (betaStar4 L R k)) := by
    refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => ?_
    have he1 : complCardEquiv hkg (eqvM i₁) = eK i₁ :=
      (complCardEquiv hkg).apply_symm_apply (eK i₁)
    have he2 : complCardEquiv hkg (eqvM i₂) = eK i₂ :=
      (complCardEquiv hkg).apply_symm_apply (eK i₂)
    rw [he1, he2]
  rw [hexp_sum, htr, hIB_eq, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) hbeta_semi

end AlphaStarSemipositive

/-! ### 5. `{0, 1, -1}` double-site swap disproof and complete Question 4.7 dichotomy -/

section SwapDisproofAndDichotomy

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]

private theorem prod_linear_eq_sum_polySymCoeff (k : ℕ) (u : Fin k → Fin 2 → ℝ) (ρ : ℝ) :
    (∏ t : Fin k, (u t 0 * ρ + u t 1)) =
      ∑ i : Fin (k + 1), polySymCoeff k u i * ρ ^ i.1 := by
  have hlin (t : Fin k) :
      u t 0 * ρ + u t 1 = ∑ b : Bool, (if b then u t 0 * ρ else u t 1) := by
    simp
  simp_rw [hlin]
  rw [Fintype.prod_sum]
  let eqv : (Fin k → Bool) ≃ Finset (Fin k) :=
    { toFun := fun f => Finset.univ.filter fun t => f t = true
      invFun := fun S t => decide (t ∈ S)
      left_inv := fun f => by
        funext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        cases f t <;> rfl
      right_inv := fun S => by
        ext t
        simp }
  rw [← Equiv.sum_comp eqv.symm]
  have hterm (S : Finset (Fin k)) :
      (∏ t : Fin k, (if eqv.symm S t then u t 0 * ρ else u t 1)) =
        (∏ t : Fin k, (if t ∈ S then u t 0 else u t 1)) * ρ ^ S.card := by
    have hpt (t : Fin k) :
        (if eqv.symm S t then u t 0 * ρ else u t 1) =
          (if t ∈ S then u t 0 else u t 1) * (if t ∈ S then ρ else 1) := by
      dsimp [eqv]
      by_cases h : t ∈ S <;> simp [h]
    simp_rw [hpt]
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  simp_rw [hterm]
  let cardIdx (S : Finset (Fin k)) : Fin (k + 1) :=
    ⟨S.card, Nat.lt_succ_of_le ((Finset.card_le_univ S).trans_eq (Fintype.card_fin k))⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := cardIdx) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfilt :
      Finset.univ.filter (fun S : Finset (Fin k) => cardIdx S = i) =
        Finset.univ.filter (fun S : Finset (Fin k) => S.card = i.1) := by
    ext S
    simp [cardIdx, Fin.ext_iff]
  rw [hfilt]
  unfold polySymCoeff
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hScard : S.card = i.1 := (Finset.mem_filter.mp hS).2
  rw [hScard]

private theorem prod_linear_of_polySymCoeff_wStar {k : ℕ} (hk3 : 3 ≤ k)
    (u : Fin k → Fin 2 → ℝ) (lam : ℝ)
    (hu : ∀ i : Fin (k + 1), polySymCoeff k u i = lam * wStar k i) (ρ : ℝ) :
    (∏ t : Fin k, (u t 0 * ρ + u t 1)) = lam * (ρ - ρ ^ 3) := by
  rw [prod_linear_eq_sum_polySymCoeff k u ρ]
  simp_rw [hu]
  let i1 : Fin (k + 1) := ⟨1, by omega⟩
  let i3 : Fin (k + 1) := ⟨3, by omega⟩
  have hi13 : i1 ≠ i3 := by intro h; have := congrArg Fin.val h; dsimp [i1, i3] at this; omega
  have hsub :
      (∑ i : Fin (k + 1), lam * wStar k i * ρ ^ i.1) =
        ∑ i ∈ ({i1, i3} : Finset (Fin (k + 1))), lam * wStar k i * ρ ^ i.1 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hnot => ?_
    have hne1 : i.1 ≠ 1 := fun h => hnot (by have hi : i = i1 := Fin.ext h; simp [hi])
    have hne3 : i.1 ≠ 3 := fun h => hnot (by have hi : i = i3 := Fin.ext h; simp [hi])
    unfold wStar
    simp [hne1, hne3]
  rw [hsub, Finset.sum_pair hi13]
  have hw1 : wStar k i1 = 1 := by unfold wStar; dsimp [i1]
  have hw3 : wStar k i3 = -1 := by unfold wStar; dsimp [i3]
  rw [hw1, hw3]
  dsimp [i1, i3]
  ring

private theorem unique_root_of_polySymCoeff_wStar {k : ℕ} (hk3 : 3 ≤ k)
    (u : Fin k → Fin 2 → ℝ) (lam : ℝ) (hlam : lam ≠ 0)
    (hu : ∀ i : Fin (k + 1), polySymCoeff k u i = lam * wStar k i)
    (ρ₀ : ℝ) (hρ₀ : ρ₀ = 0 ∨ ρ₀ = 1 ∨ ρ₀ = -1) :
    ∃ t₀ : Fin k,
      u t₀ 0 * ρ₀ + u t₀ 1 = 0 ∧
      ∀ t : Fin k, t ≠ t₀ → u t 0 * ρ₀ + u t 1 ≠ 0 := by
  have hpoly := prod_linear_of_polySymCoeff_wStar hk3 u lam hu
  have hzero_at : (∏ t : Fin k, (u t 0 * ρ₀ + u t 1)) = 0 := by
    rw [hpoly ρ₀]
    rcases hρ₀ with rfl | rfl | rfl <;> ring
  obtain ⟨t₀, _, ht₀_root⟩ := Finset.prod_eq_zero_iff.mp hzero_at
  refine ⟨t₀, ht₀_root, fun t₁ ht₁ ht₁_root => ?_⟩
  have hfac₀ (ρ : ℝ) : u t₀ 0 * ρ + u t₀ 1 = u t₀ 0 * (ρ - ρ₀) := by linarith
  have hfac₁ (ρ : ℝ) : u t₁ 0 * ρ + u t₁ 1 = u t₁ 0 * (ρ - ρ₀) := by linarith
  let R : Finset (Fin k) := (Finset.univ.erase t₀).erase t₁
  have ht₁_mem : t₁ ∈ (Finset.univ : Finset (Fin k)).erase t₀ :=
    Finset.mem_erase.mpr ⟨ht₁, Finset.mem_univ t₁⟩
  have huniv_eq : insert t₀ (insert t₁ R) = (Finset.univ : Finset (Fin k)) := by
    dsimp [R]
    rw [Finset.insert_erase ht₁_mem, Finset.insert_erase (Finset.mem_univ t₀)]
  have ht₀_not : t₀ ∉ insert t₁ R := by
    dsimp [R]
    rw [Finset.insert_erase ht₁_mem]
    exact Finset.notMem_erase t₀ Finset.univ
  have ht₁_not : t₁ ∉ R := Finset.notMem_erase t₁ _
  have hprod_fac (ρ : ℝ) :
      lam * (ρ - ρ ^ 3) =
        (ρ - ρ₀) ^ 2 * (u t₀ 0 * u t₁ 0 * ∏ t ∈ R, (u t 0 * ρ + u t 1)) := by
    rw [← hpoly ρ, ← huniv_eq, Finset.prod_insert ht₀_not, Finset.prod_insert ht₁_not,
      hfac₀ ρ, hfac₁ ρ]
    ring
  let M : ℝ := |u t₀ 0| * |u t₁ 0| * ∏ t ∈ R, (2 * |u t 0| + |u t 1|)
  have hM_nonneg : 0 ≤ M :=
    mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (Finset.prod_nonneg fun t _ => by positivity)
  have hlam_pos : 0 < |lam| := abs_pos.mpr hlam
  have hden_pos : 0 < 4 * (M + 1) := by linarith
  let ε : ℝ := min (1 / 2) (|lam| / (4 * (M + 1)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hlam_pos hden_pos)
  have hε_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_bound : ε * M < |lam| / 4 := by
    have hle : ε ≤ |lam| / (4 * (M + 1)) := min_le_right _ _
    have hmul : ε * (4 * (M + 1)) ≤ |lam| := (le_div_iff₀ hden_pos).mp hle
    nlinarith
  let ρ : ℝ := ρ₀ + ε
  have hρ_abs : |ρ| ≤ 2 := by
    dsimp [ρ]
    rcases hρ₀ with rfl | rfl | rfl <;> (rw [abs_le]; constructor <;> linarith)
  have hprod_abs_le :
      ∀ S : Finset (Fin k),
        |∏ t ∈ S, (u t 0 * ρ + u t 1)| ≤ ∏ t ∈ S, (2 * |u t 0| + |u t 1|) := by
    intro S
    refine Finset.induction_on S (by simp) fun t s hts ih => ?_
    rw [Finset.prod_insert hts, Finset.prod_insert hts, abs_mul]
    have hpt : |u t 0 * ρ + u t 1| ≤ 2 * |u t 0| + |u t 1| := by
      calc
        |u t 0 * ρ + u t 1| ≤ |u t 0 * ρ| + |u t 1| := abs_add_le _ _
        _ = |u t 0| * |ρ| + |u t 1| := by rw [abs_mul]
        _ ≤ |u t 0| * 2 + |u t 1| := by nlinarith [abs_nonneg (u t 0)]
        _ = 2 * |u t 0| + |u t 1| := by ring
    exact mul_le_mul hpt ih (abs_nonneg _) (by positivity)
  have hC_le : |u t₀ 0 * u t₁ 0 * ∏ t ∈ R, (u t 0 * ρ + u t 1)| ≤ M := by
    rw [abs_mul, abs_mul]
    dsimp only [M]
    exact mul_le_mul_of_nonneg_left (hprod_abs_le R) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hRHS_lt :
      |(ρ - ρ₀) ^ 2 * (u t₀ 0 * u t₁ 0 * ∏ t ∈ R, (u t 0 * ρ + u t 1))| <
        ε * (|lam| / 4) := by
    have hdiff : ρ - ρ₀ = ε := by dsimp [ρ]; ring
    rw [hdiff, abs_mul, abs_pow, abs_of_pos hε_pos]
    nlinarith [abs_nonneg (u t₀ 0 * u t₁ 0 * ∏ t ∈ R, (u t 0 * ρ + u t 1))]
  have hcubic_lb : (3 / 4 : ℝ) * ε ≤ |ρ - ρ ^ 3| := by
    dsimp [ρ]
    rcases hρ₀ with rfl | rfl | rfl
    · have hId : 0 + ε - (0 + ε) ^ 3 = ε * (1 - ε ^ 2) := by ring
      have h1 : (3 / 4 : ℝ) ≤ 1 - ε ^ 2 := by nlinarith
      exact le_trans (by rw [hId]; nlinarith) (le_abs_self _)
    · have hId : -((1 + ε) - (1 + ε) ^ 3) = ε * (2 + 3 * ε + ε ^ 2) := by ring
      have h1 : (3 / 4 : ℝ) ≤ 2 + 3 * ε + ε ^ 2 := by nlinarith [sq_nonneg ε]
      exact le_trans (by nlinarith) (neg_le_abs _)
    · have hId : -((-1 + ε) - (-1 + ε) ^ 3) = ε * ((1 - ε) * (2 - ε)) := by ring
      have h1 : (3 / 4 : ℝ) ≤ (1 - ε) * (2 - ε) := by nlinarith
      exact le_trans (by nlinarith) (neg_le_abs _)
  have hLHS_ge : (3 / 4 : ℝ) * ε * |lam| ≤ |lam * (ρ - ρ ^ 3)| := by
    rw [abs_mul]
    nlinarith
  have hEq_abs := congrArg abs (hprod_fac ρ)
  nlinarith

private theorem collinear_of_outerProduct_eq_weighted_sum
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {k : ℕ} (hk3 : 3 ≤ k)
    (μ κ : ℝ) (hμ : 0 < μ) (hκ : 0 < κ)
    (c : ι₁ → ℝ) (hc_nonneg : ∀ r, 0 ≤ c r)
    (wt : ι₁ → ι₂ → ℝ) (hwt_nonneg : ∀ r σ, 0 ≤ wt r σ)
    (wVec : ι₁ → ι₂ → Fin (k + 1) → ℝ)
    (hblock_eq : ∀ i j : Fin (k + 1),
      μ * wStar k i * wStar k j =
        κ * ∑ r : ι₁, c r * ∑ σ : ι₂, wt r σ * wVec r σ i * wVec r σ j) :
    (∃ r₀ σ₀, 0 < c r₀ ∧ 0 < wt r₀ σ₀ ∧ wVec r₀ σ₀ ⟨1, by omega⟩ ≠ 0) ∧
    (∀ r σ, 0 < c r → 0 < wt r σ → ∀ i : Fin (k + 1),
      wVec r σ i = wVec r σ ⟨1, by omega⟩ * wStar k i) := by
  let i1 : Fin (k + 1) := ⟨1, by omega⟩
  let i3 : Fin (k + 1) := ⟨3, by omega⟩
  have hi13 : i1 ≠ i3 := by intro h; have := congrArg Fin.val h; dsimp [i1, i3] at this; omega
  have hw1 : wStar k i1 = 1 := by unfold wStar; dsimp [i1]
  have hw3 : wStar k i3 = -1 := by unfold wStar; dsimp [i3]
  refine ⟨?_, fun r σ hcr hwt i => ?_⟩
  · by_contra hall
    push Not at hall
    have h11 := hblock_eq i1 i1
    rw [hw1] at h11
    have hRHS0 : ∑ r : ι₁, c r * ∑ σ : ι₂, wt r σ * wVec r σ i1 * wVec r σ i1 = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hcr : 0 < c r
      · have hinner0 : ∑ σ : ι₂, wt r σ * wVec r σ i1 * wVec r σ i1 = 0 := by
          refine Finset.sum_eq_zero fun σ _ => ?_
          by_cases hwt : 0 < wt r σ
          · rw [hall r σ hcr hwt]; ring
          · rw [le_antisymm (not_lt.mp hwt) (hwt_nonneg r σ)]; ring
        rw [hinner0, mul_zero]
      · rw [le_antisymm (not_lt.mp hcr) (hc_nonneg r), zero_mul]
    rw [hRHS0, mul_zero] at h11
    linarith
  · have horth (z : Fin (k + 1) → ℝ) (hz : ∑ a : Fin (k + 1), wStar k a * z a = 0) :
        ∑ a : Fin (k + 1), wVec r σ a * z a = 0 := by
      have hquad :
          ∑ a : Fin (k + 1), ∑ b : Fin (k + 1),
            (μ * wStar k a * wStar k b) * (z a * z b) =
          ∑ a : Fin (k + 1), ∑ b : Fin (k + 1),
            (κ * ∑ r' : ι₁, c r' * ∑ σ' : ι₂, wt r' σ' * wVec r' σ' a * wVec r' σ' b) *
              (z a * z b) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hblock_eq a b]
      have hLHS0 :
          (∑ a : Fin (k + 1), ∑ b : Fin (k + 1),
            (μ * wStar k a * wStar k b) * (z a * z b)) =
          μ * (∑ a : Fin (k + 1), wStar k a * z a) ^ 2 := by
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [hz, zero_pow (by decide), mul_zero] at hLHS0
      have hRHS_sq :
          (∑ a : Fin (k + 1), ∑ b : Fin (k + 1),
            (κ * ∑ r' : ι₁, c r' * ∑ σ' : ι₂, wt r' σ' * wVec r' σ' a * wVec r' σ' b) *
              (z a * z b)) =
          κ * ∑ r' : ι₁, c r' * ∑ σ' : ι₂, wt r' σ' * (∑ a : Fin (k + 1), wVec r' σ' a * z a) ^ 2 := by
        have hinner_swap :
            (∑ a : Fin (k + 1), ∑ b : Fin (k + 1),
              (∑ r' : ι₁, c r' * ∑ σ' : ι₂, wt r' σ' * wVec r' σ' a * wVec r' σ' b) *
                (z a * z b)) =
            ∑ r' : ι₁, c r' * ∑ σ' : ι₂, wt r' σ' * (∑ a : Fin (k + 1), wVec r' σ' a * z a) ^ 2 := by
          trans (∑ a : Fin (k + 1), ∑ b : Fin (k + 1), ∑ r' : ι₁, ∑ σ' : ι₂,
            c r' * (wt r' σ' * wVec r' σ' a * wVec r' σ' b) * (z a * z b))
          · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          trans (∑ b : Fin (k + 1), ∑ r' : ι₁, ∑ a : Fin (k + 1), ∑ σ' : ι₂,
            c r' * (wt r' σ' * wVec r' σ' a * wVec r' σ' b) * (z a * z b))
          · refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r' _ => ?_
          rw [Finset.sum_comm]
          trans (∑ a : Fin (k + 1), ∑ σ' : ι₂, ∑ b : Fin (k + 1),
            c r' * (wt r' σ' * wVec r' σ' a * wVec r' σ' b) * (z a * z b))
          · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ' _ => ?_
          rw [sq, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
        rw [← hinner_swap, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [hLHS0, hRHS_sq] at hquad
      have hsum_zero :
          ∑ r' : ι₁, c r' * ∑ σ' : ι₂, wt r' σ' * (∑ a : Fin (k + 1), wVec r' σ' a * z a) ^ 2 = 0 :=
        (mul_eq_zero.mp hquad.symm).resolve_left (ne_of_gt hκ)
      have hr_zero :
          c r * ∑ σ' : ι₂, wt r σ' * (∑ a : Fin (k + 1), wVec r σ' a * z a) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun r' _ =>
          mul_nonneg (hc_nonneg r')
            (Finset.sum_nonneg fun σ' _ => mul_nonneg (hwt_nonneg r' σ') (sq_nonneg _))).mp
          hsum_zero r (Finset.mem_univ r)
      have hσ_sum_zero :
          ∑ σ' : ι₂, wt r σ' * (∑ a : Fin (k + 1), wVec r σ' a * z a) ^ 2 = 0 :=
        (mul_eq_zero.mp hr_zero).resolve_left (ne_of_gt hcr)
      have hσ_zero :
          wt r σ * (∑ a : Fin (k + 1), wVec r σ a * z a) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun σ' _ =>
          mul_nonneg (hwt_nonneg r σ') (sq_nonneg _)).mp
          hσ_sum_zero σ (Finset.mem_univ σ)
      have hsq_eq : (∑ a : Fin (k + 1), wVec r σ a * z a) ^ 2 = 0 :=
        (mul_eq_zero.mp hσ_zero).resolve_left (ne_of_gt hwt)
      exact sq_eq_zero_iff.mp hsq_eq
    by_cases hi1 : i = i1
    · subst hi1; rw [hw1, mul_one]
    · by_cases hi3 : i = i3
      · subst hi3
        let z : Fin (k + 1) → ℝ := fun a => if a = i1 then 1 else if a = i3 then 1 else 0
        have hz_orth : ∑ a : Fin (k + 1), wStar k a * z a = 0 := by
          have hsub :
              (∑ a : Fin (k + 1), wStar k a * z a) =
                ∑ a ∈ ({i1, i3} : Finset (Fin (k + 1))), wStar k a * z a := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun a _ hnot => ?_
            have h1 : a ≠ i1 := fun h => hnot (by simp [h])
            have h3 : a ≠ i3 := fun h => hnot (by simp [h])
            simp [z, h1, h3]
          rw [hsub, Finset.sum_pair hi13]
          simp [z, hw1, hw3, hi13.symm]
        have hres := horth z hz_orth
        have hsub :
            (∑ a : Fin (k + 1), wVec r σ a * z a) =
              ∑ a ∈ ({i1, i3} : Finset (Fin (k + 1))), wVec r σ a * z a := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun a _ hnot => ?_
          have h1 : a ≠ i1 := fun h => hnot (by simp [h])
          have h3 : a ≠ i3 := fun h => hnot (by simp [h])
          simp [z, h1, h3]
        rw [hsub, Finset.sum_pair hi13] at hres
        simp only [z, ↓reduceIte, hi13.symm, mul_one] at hres
        rw [hw3]
        linarith
      · let z : Fin (k + 1) → ℝ := fun a => if a = i then 1 else 0
        have hz_orth : ∑ a : Fin (k + 1), wStar k a * z a = 0 := by
          rw [Finset.sum_eq_single i]
          · have h1 : i.1 ≠ 1 := fun h => hi1 (Fin.ext h)
            have h3 : i.1 ≠ 3 := fun h => hi3 (Fin.ext h)
            unfold wStar; simp [z, h1, h3]
          · intro a _ hai; simp [z, hai]
          · simp
        have hres := horth z hz_orth
        rw [Finset.sum_eq_single i (fun a _ hai => by simp [z, hai]) (by simp)] at hres
        simp only [z, ↓reduceIte, mul_one] at hres
        have h1 : i.1 ≠ 1 := fun h => hi1 (Fin.ext h)
        have h3 : i.1 ≠ 3 := fun h => hi3 (Fin.ext h)
        unfold wStar
        simp [hres, h1, h3]

theorem alphaStar_not_mem_symPsef1Canonical
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g k : ℕ} (hk3 : 3 ≤ k) (hkg_lt : k < g) (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u) :
    alphaStar L R g k ∉ SymPsef1CanonicalCone L R 2 (2 * g - k) := by
  intro hsym
  have hkg : k ≤ g := Nat.le_of_lt hkg_lt
  have hprod_cone : alphaStar L R g k ∈ RankOneProductCone L R 2 (2 * g - k) := by
    rw [← symPsef1Canonical_two_eq_rankOneProductCone L R (by omega : 1 ≤ g) hB (2 * g - k)]
    exact hsym
  obtain ⟨M, c, v, hc_nonneg, hdecomp⟩ := hprod_cone
  let dblWt (r : Fin M) (σ : Equiv.Perm (Fin (2 * g - k))) : ℝ :=
    ∏ s : Fin (g - k),
      (det2Vec (v r (σ (dblIdx0 hkg s))) (v r (σ (dblIdx1 hkg s)))) ^ 2
  have hdblWt_nonneg (r : Fin M) (σ : Equiv.Perm (Fin (2 * g - k))) : 0 ≤ dblWt r σ :=
    Finset.prod_nonneg fun _ _ => sq_nonneg _
  let wVec (r : Fin M) (σ : Equiv.Perm (Fin (2 * g - k))) (i : Fin (k + 1)) : ℝ :=
    polySymCoeff k (fun t => v r (σ (sngIdx hkg t))) i
  have hblock_eq (i j : Fin (k + 1)) :
      ((Nat.factorial k : ℝ) / (Nat.factorial (k - 3) : ℝ)) * wStar k i * wStar k j =
        ((2 : ℝ) ^ (g - k))⁻¹ *
          ∑ r : Fin M, c r *
            ∑ σ : Equiv.Perm (Fin (2 * g - k)),
              dblWt r σ * wVec r σ i * wVec r σ j := by
    have hL := hermiteTopSymBlock_alphaStar L R hk3 hkg_lt hB u hu i j
    rw [← hL, hdecomp, hermiteTopSymBlock_sum]
    simp only [Matrix.sum_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hermiteTopSymBlock_real_smul, Matrix.smul_apply, smul_eq_mul,
      hermiteTopSymBlock_iterCup_rankOneDivisor L R hkg hB u hu (v r) i j]
    dsimp only [dblWt, wVec]
    ring
  obtain ⟨⟨r₀, σ₀, hcr₀, hwt₀, hlam₀⟩, hcollinear⟩ :=
    collinear_of_outerProduct_eq_weighted_sum hk3
      ((Nat.factorial k : ℝ) / (Nat.factorial (k - 3) : ℝ))
      (((2 : ℝ) ^ (g - k))⁻¹)
      (by positivity) (inv_pos.mpr (by positivity))
      c hc_nonneg dblWt hdblWt_nonneg wVec hblock_eq
  let i1 : Fin (k + 1) := ⟨1, by omega⟩
  let vr := v r₀
  let u₀ (t : Fin k) : Fin 2 → ℝ := vr (σ₀ (sngIdx hkg t))
  let lam₀ : ℝ := wVec r₀ σ₀ i1
  have hu₀_poly (i : Fin (k + 1)) : polySymCoeff k u₀ i = lam₀ * wStar k i :=
    hcollinear r₀ σ₀ hcr₀ hwt₀ i
  -- Inspect first double site `s₀ = 0` (`k < g` guarantees `0 < g - k`)
  let s₀ : Fin (g - k) := ⟨0, by omega⟩
  let p := σ₀ (dblIdx0 hkg s₀)
  let q := σ₀ (dblIdx1 hkg s₀)
  have hdet_pq : det2Vec (vr p) (vr q) ≠ 0 := by
    intro h0
    have hprod0 : dblWt r₀ σ₀ = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ s₀) (by rw [h0, zero_pow (by decide)])
    linarith
  let Lp (ρ : ℝ) : ℝ := vr p 0 * ρ + vr p 1
  let Lq (ρ : ℝ) : ℝ := vr q 0 * ρ + vr q 1
  have hLp_at_most_one (ρ₁ ρ₂ : ℝ) (h1 : Lp ρ₁ = 0) (h2 : Lp ρ₂ = 0) (hne : ρ₁ ≠ ρ₂) : False := by
    have h0 : vr p 0 * (ρ₁ - ρ₂) = 0 := by dsimp [Lp] at h1 h2; linarith
    have hp0 : vr p 0 = 0 := (mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hne)
    have hp1 : vr p 1 = 0 := by dsimp [Lp] at h1; rw [hp0, zero_mul, zero_add] at h1; exact h1
    apply hdet_pq
    unfold det2Vec; rw [hp0, hp1]; ring
  have hLq_at_most_one (ρ₁ ρ₂ : ℝ) (h1 : Lq ρ₁ = 0) (h2 : Lq ρ₂ = 0) (hne : ρ₁ ≠ ρ₂) : False := by
    have h0 : vr q 0 * (ρ₁ - ρ₂) = 0 := by dsimp [Lq] at h1 h2; linarith
    have hq0 : vr q 0 = 0 := (mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hne)
    have hq1 : vr q 1 = 0 := by dsimp [Lq] at h1; rw [hq0, zero_mul, zero_add] at h1; exact h1
    apply hdet_pq
    unfold det2Vec; rw [hq0, hq1]; ring
  -- Pick `ρ_star ∈ {0, 1, -1}` avoiding the roots of `Lp` and `Lq`
  have hex_rho_star :
      ∃ ρ_star : ℝ, (ρ_star = 0 ∨ ρ_star = 1 ∨ ρ_star = -1) ∧
        Lp ρ_star ≠ 0 ∧ Lq ρ_star ≠ 0 := by
    by_cases hp0 : Lp 0 = 0
    · have hp1 : Lp 1 ≠ 0 := fun h => hLp_at_most_one 0 1 hp0 h (by norm_num)
      have hpm1 : Lp (-1) ≠ 0 := fun h => hLp_at_most_one 0 (-1) hp0 h (by norm_num)
      by_cases hq1 : Lq 1 = 0
      · have hqm1 : Lq (-1) ≠ 0 := fun h => hLq_at_most_one 1 (-1) hq1 h (by norm_num)
        exact ⟨-1, Or.inr (Or.inr rfl), hpm1, hqm1⟩
      · exact ⟨1, Or.inr (Or.inl rfl), hp1, hq1⟩
    · by_cases hq0 : Lq 0 = 0
      · have hq1 : Lq 1 ≠ 0 := fun h => hLq_at_most_one 0 1 hq0 h (by norm_num)
        have hqm1 : Lq (-1) ≠ 0 := fun h => hLq_at_most_one 0 (-1) hq0 h (by norm_num)
        by_cases hp1 : Lp 1 = 0
        · have hpm1 : Lp (-1) ≠ 0 := fun h => hLp_at_most_one 1 (-1) hp1 h (by norm_num)
          exact ⟨-1, Or.inr (Or.inr rfl), hpm1, hqm1⟩
        · exact ⟨1, Or.inr (Or.inl rfl), hp1, hq1⟩
      · exact ⟨0, Or.inl rfl, hp0, hq0⟩
  obtain ⟨ρ_star, hρ_star_mem, hLp_ne, hLq_ne⟩ := hex_rho_star
  obtain ⟨t_star, ht_star_root, ht_star_uniq⟩ :=
    unique_root_of_polySymCoeff_wStar hk3 u₀ lam₀ hlam₀ hu₀_poly ρ_star hρ_star_mem
  -- Verify `det2Vec (u₀ t_star) (vr q) ≠ 0`
  have hu_tstar_0_ne : u₀ t_star 0 ≠ 0 := by
    intro hu00
    have hu01 : u₀ t_star 1 = 0 := by
      have hr := ht_star_root
      rw [hu00, zero_mul, zero_add] at hr
      exact hr
    have hprod2 := prod_linear_of_polySymCoeff_wStar hk3 u₀ lam₀ hu₀_poly 2
    have hzero2 : (∏ t : Fin k, (u₀ t 0 * 2 + u₀ t 1)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ t_star) (by rw [hu00, hu01]; ring)
    rw [hzero2] at hprod2
    apply hlam₀
    linarith
  have hdet_u_q : det2Vec (u₀ t_star) (vr q) ≠ 0 := by
    have hcalc : det2Vec (u₀ t_star) (vr q) = u₀ t_star 0 * Lq ρ_star := by
      unfold det2Vec
      dsimp only [Lq]
      have h1 : u₀ t_star 1 = -(u₀ t_star 0 * ρ_star) := by linarith
      rw [h1]
      ring
    rw [hcalc]
    exact mul_ne_zero hu_tstar_0_ne hLq_ne
  -- Swap `sngIdx hkg t_star` with `dblIdx0 hkg s₀`
  let σ₁ : Equiv.Perm (Fin (2 * g - k)) :=
    σ₀ * Equiv.swap (sngIdx hkg t_star) (dblIdx0 hkg s₀)
  have hsng_ne_dbl0 (t : Fin k) (s : Fin (g - k)) : sngIdx hkg t ≠ dblIdx0 hkg s := by
    intro h; have hv := congrArg Fin.val h; dsimp [sngIdx, dblIdx0] at hv; omega
  have hdbl1_ne_sng (s : Fin (g - k)) (t : Fin k) : dblIdx1 hkg s ≠ sngIdx hkg t := by
    intro h; have hv := congrArg Fin.val h; dsimp [sngIdx, dblIdx1] at hv; omega
  have hdbl1_ne_dbl0 (s₁ s₂ : Fin (g - k)) : dblIdx1 hkg s₁ ≠ dblIdx0 hkg s₂ := by
    intro h; have hv := congrArg Fin.val h; dsimp [dblIdx0, dblIdx1] at hv; omega
  have hwt₁ : 0 < dblWt r₀ σ₁ := by
    refine Finset.prod_pos fun s _ => ?_
    have h1_eq : σ₁ (dblIdx1 hkg s) = σ₀ (dblIdx1 hkg s) := by
      change σ₀ (Equiv.swap _ _ (dblIdx1 hkg s)) = _
      rw [Equiv.swap_apply_of_ne_of_ne (hdbl1_ne_sng s t_star) (hdbl1_ne_dbl0 s s₀)]
    rw [h1_eq]
    by_cases hs : s = s₀
    · rw [hs]
      have h0_eq : σ₁ (dblIdx0 hkg s₀) = σ₀ (sngIdx hkg t_star) := by
        change σ₀ (Equiv.swap _ _ (dblIdx0 hkg s₀)) = _
        rw [Equiv.swap_apply_right]
      rw [h0_eq]
      exact sq_pos_of_ne_zero hdet_u_q
    · have hd0_ne : dblIdx0 hkg s ≠ dblIdx0 hkg s₀ := by
        intro h; apply hs; have hv := congrArg Fin.val h; dsimp [dblIdx0] at hv; exact Fin.ext (by omega)
      have h0_eq : σ₁ (dblIdx0 hkg s) = σ₀ (dblIdx0 hkg s) := by
        change σ₀ (Equiv.swap _ _ (dblIdx0 hkg s)) = _
        rw [Equiv.swap_apply_of_ne_of_ne (hsng_ne_dbl0 t_star s).symm hd0_ne]
      rw [h0_eq]
      have hne_s : (det2Vec (vr (σ₀ (dblIdx0 hkg s))) (vr (σ₀ (dblIdx1 hkg s)))) ^ 2 ≠ 0 := by
        intro h0
        have hp0 : dblWt r₀ σ₀ = 0 := Finset.prod_eq_zero (Finset.mem_univ s) h0
        linarith
      exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne_s)
  -- Active `(r₀, σ₁)` must also vanish at `ρ_star`, yet all `k` linear factors are nonzero!
  have hu₁_poly (i : Fin (k + 1)) :
      polySymCoeff k (fun t => vr (σ₁ (sngIdx hkg t))) i = wVec r₀ σ₁ i1 * wStar k i :=
    hcollinear r₀ σ₁ hcr₀ hwt₁ i
  have hpoly₁ := prod_linear_of_polySymCoeff_wStar hk3
    (fun t => vr (σ₁ (sngIdx hkg t))) (wVec r₀ σ₁ i1) hu₁_poly ρ_star
  have hRHS₁_zero : wVec r₀ σ₁ i1 * (ρ_star - ρ_star ^ 3) = 0 := by
    rcases hρ_star_mem with rfl | rfl | rfl <;> ring
  rw [hRHS₁_zero] at hpoly₁
  have hLHS₁_ne : (∏ t : Fin k, (vr (σ₁ (sngIdx hkg t)) 0 * ρ_star + vr (σ₁ (sngIdx hkg t)) 1)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun t _ => ?_
    by_cases ht : t = t_star
    · rw [ht]
      have hswap_t : σ₁ (sngIdx hkg t_star) = p := by
        change σ₀ (Equiv.swap _ _ (sngIdx hkg t_star)) = p
        rw [Equiv.swap_apply_left]
      rw [hswap_t]
      exact hLp_ne
    · have hsng_ne : sngIdx hkg t ≠ sngIdx hkg t_star := by
        intro h; apply ht; have hv := congrArg Fin.val h; dsimp [sngIdx] at hv; exact Fin.ext hv
      have hkeep_t : σ₁ (sngIdx hkg t) = σ₀ (sngIdx hkg t) := by
        change σ₀ (Equiv.swap _ _ (sngIdx hkg t)) = _
        rw [Equiv.swap_apply_of_ne_of_ne hsng_ne (hsng_ne_dbl0 t s₀)]
      rw [hkeep_t]
      exact ht_star_uniq t ht
  exact hLHS₁_ne hpoly₁

/-- **Complete Dichotomy for the Second Half of Rempel Question 4.7 (`codimension 2g - k`, `1 ≤ k ≤ g`)**:
The rank-`1` `hermiteTopSymBlock` extremal-ray characterization on `N^{2g-k}_can(A × A)` holds
if and only if `k = 1 ∨ k = 2 ∨ k = g`. -/
theorem question4_7_secondHalf_iff
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g k : ℕ} (hk : 1 ≤ k) (hkg : k ≤ g) (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u) :
    (∀ α : TorusDeRhamCohomology (powerLattice L 2) (2 * (2 * g - k)),
      α ∈ CanonicalCycleSpace L R 2 (2 * g - k) →
        (IsExtremalConeElement (SymPsef1CanonicalCone L R 2 (2 * g - k)) α ↔
          (α ∈ SemiCanonicalCone L R 2 (2 * g - k) ∧
            Matrix.rank (hermiteTopSymBlock L hkg u α) = 1))) ↔
      (k = 1 ∨ k = 2 ∨ k = g) := by
  constructor
  · intro hall
    by_contra hnot
    have hk3 : 3 ≤ k := by omega
    have hkg_lt : k < g := by omega
    have hiff := hall (alphaStar L R g k) (alphaStar_mem_canonicalCycleSpace L R g k)
    have hextr : IsExtremalConeElement
        (SymPsef1CanonicalCone L R 2 (2 * g - k)) (alphaStar L R g k) :=
      hiff.mpr ⟨alphaStar_mem_semiCanonical L R hk3 hkg_lt hB u hu,
        hermiteTopSymBlock_alphaStar_rank_one L R hk3 hkg_lt hB u hu⟩
    exact alphaStar_not_mem_symPsef1Canonical L R hk3 hkg_lt hB u hu hextr.1
  · rintro (rfl | rfl | rfl)
    · intro α hα_can
      exact question4_7_secondHalf_at_one L R hkg hkg hB u hu hα_can
    · intro α hα_can
      exact question4_7_secondHalf_at_two L R hkg hB u hu hα_can
    · intro α hα_can
      exact question4_7_secondHalf_at_top L R hk hkg hB u hu hα_can

end SwapDisproofAndDichotomy

/-- Complete proof of `Claim.rempelQuestion4_7_rankOneExtremalDichotomy`. -/
public theorem rempelQuestion4_7_rankOneExtremalDichotomy_proof :
    Claim.rempelQuestion4_7_rankOneExtremalDichotomy := by
  intro g hg
  refine ⟨exists_standard_ppav g, ?_⟩
  intro V _ _ _ _ _ L _ _ R hB
  refine ⟨exists_riemannOrthonormalBasis R hB, fun u hu => ⟨?_, ?_⟩⟩
  · intro k hk hkg α hα_can
    exact question4_7_firstHalf_iff L R hk hkg hB u hu hα_can
  · intro k hk hkg
    exact question4_7_secondHalf_iff L R hk hkg hB u hu

end TruthMines.Results.AbelianCyclePositivityCones
