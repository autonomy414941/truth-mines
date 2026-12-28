module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import TruthMines.Results.AnisotropicToricMPoints.AnisotropicTorusAdeles
public import TruthMines.Results.AnisotropicToricMPoints.Statement
public import TruthMines.Results.AnisotropicToricMPoints.Defs

import TruthMines.Results.AnisotropicToricMPoints.ToricPerronTauberian

open Filter Finset Topology
open scoped Classical BigOperators NumberField
open TruthMines.Core.NumberTheory.Arith

@[expose] public noncomputable section

namespace TruthMines.Results.AnisotropicToricMPoints

private lemma toricPicardRank_eq_rayOrbitCount
    {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    (h_aniso : IsAnisotropicTorus ρ)
    [Fintype R] [DecidableEq R] (fan : SmoothCompleteToricFan M ρ R) :
    toricPicardRank fan = rayOrbitCount fan := by
  have hbot : gInvariantPrincipalToricDiv fan = ⊥ := by
    rw [eq_bot_iff]
    intro d hd_mem
    rcases hd_mem with ⟨c, m₀, hc⟩
    rw [Submodule.mem_bot]
    ext i
    change d.1 i = 0
    by_cases hc0 : c = 0
    · rw [hc i, hc0, zero_mul]
    · have hm₀ : m₀ = 0 := by
        apply h_aniso m₀
        intro σ
        have hray : ∀ j : R, fan.rayGen j (ρ σ m₀) = fan.rayGen j m₀ := by
          intro j
          have heq1 : fan.rayGen (fan.rayAct σ⁻¹ j) (ρ σ⁻¹ (ρ σ m₀)) = fan.rayGen j (ρ σ m₀) :=
            fan.rayGen_equivariant σ⁻¹ j (ρ σ m₀)
          have hinv : ρ σ⁻¹ (ρ σ m₀) = m₀ := by
            change ((ρ σ⁻¹ * ρ σ) m₀) = m₀
            rw [← map_mul, inv_mul_cancel, map_one]
            rfl
          rw [hinv] at heq1
          have hq : c * (fan.rayGen j (ρ σ m₀) : ℚ) = c * (fan.rayGen j m₀ : ℚ) := by
            rw [← heq1, ← hc (fan.rayAct σ⁻¹ j), d.2 σ⁻¹ j, hc j]
          exact Int.cast_injective (mul_left_cancel₀ hc0 hq)
        obtain ⟨τ, hτ⟩ := fan.nonempty_maxCones
        have hsp1 := fan.smooth_span hτ (ρ σ m₀)
        have hsp2 := fan.smooth_span hτ m₀
        exact hsp1.trans ((sum_congr rfl fun j _ => by rw [hray j]).trans hsp2.symm)
      rw [hc i, hm₀, map_zero, Int.cast_zero, mul_zero]
  let _ : MulAction Gal(E/K) R := fanRayMulAction fan
  have hfin : Finite (Quotient (MulAction.orbitRel Gal(E/K) R)) :=
    Finite.of_surjective _ Quotient.mk_surjective
  let _ : Fintype (Quotient (MulAction.orbitRel Gal(E/K) R)) := Fintype.ofFinite _
  let e : gInvariantToricDiv fan ≃ₗ[ℚ] (Quotient (MulAction.orbitRel Gal(E/K) R) → ℚ) :=
    { toFun := fun d q =>
        Quotient.liftOn' q d.1 (fun a b hab => by
          rcases MulAction.mem_orbit_iff.mp hab with ⟨σ, rfl⟩
          exact d.2 σ b)
      invFun := fun f =>
        ⟨fun i => f (Quotient.mk _ i), fun σ i =>
          congrArg f (Quotient.sound (MulAction.mem_orbit i σ))⟩
      map_add' := fun d₁ d₂ => by
        ext q
        obtain ⟨i, rfl⟩ := Quotient.exists_rep q
        rfl
      map_smul' := fun a d => by
        ext q
        obtain ⟨i, rfl⟩ := Quotient.exists_rep q
        rfl
      left_inv := fun d => by ext i; rfl
      right_inv := fun f => by
        ext q
        obtain ⟨i, rfl⟩ := Quotient.exists_rep q
        rfl }
  unfold toricPicardRank rayOrbitCount
  change Module.finrank ℚ (gInvariantToricDiv fan ⧸ gInvariantPrincipalToricDiv fan) =
    Nat.card (Quotient (MulAction.orbitRel Gal(E/K) R))
  rw [(Submodule.quotEquivOfEqBot _ hbot).finrank_eq, e.finrank_eq, Module.finrank_pi]
  simp [Nat.card_eq_fintype_card]

private def rayOrbitFinset {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (i : R) : Finset R :=
  univ.filter (fun j => ∃ σ : Gal(E/K), fan.rayAct σ i = j)

private lemma self_mem_rayOrbitFinset {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (i : R) :
    i ∈ rayOrbitFinset fan i := by
  simp only [rayOrbitFinset, mem_filter, mem_univ, true_and]
  exact ⟨1, by simp [map_one]⟩

private lemma rayOrbitFinset_eq_of_mem {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) {i j : R} (hj : j ∈ rayOrbitFinset fan i) :
    rayOrbitFinset fan j = rayOrbitFinset fan i := by
  simp only [rayOrbitFinset, mem_filter, mem_univ, true_and] at hj
  rcases hj with ⟨σ, rfl⟩
  ext k
  simp only [rayOrbitFinset, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨τ, rfl⟩
    exact ⟨τ * σ, by simp [map_mul, Equiv.Perm.mul_apply]⟩
  · rintro ⟨τ, rfl⟩
    exact ⟨τ * σ⁻¹, by simp [map_mul, Equiv.Perm.mul_apply]⟩

private lemma sum_rayOrbitFinset_translate {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (σ : Gal(E/K)) (n : R → ℕ) (i : R) :
    ∑ j ∈ rayOrbitFinset fan i, n (fan.rayAct σ⁻¹ j) =
      ∑ k ∈ rayOrbitFinset fan (fan.rayAct σ⁻¹ i), n k := by
  refine Finset.sum_equiv (fan.rayAct σ⁻¹) (fun j => ?_) (fun _ _ => rfl)
  simp only [rayOrbitFinset, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨τ, rfl⟩
    refine ⟨σ⁻¹ * τ * σ, ?_⟩
    simp [map_mul, Equiv.Perm.mul_apply]
  · rintro ⟨τ, hτ⟩
    refine ⟨σ * τ * σ⁻¹, ?_⟩
    have h1 := congrArg (fan.rayAct σ) hτ
    simpa [map_mul, Equiv.Perm.mul_apply] using h1

private lemma darmon_subset_campana {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (m : R → ℕ) :
    darmonMultiplicitySet fan m ⊆ campanaMultiplicitySet fan m := by
  intro n hn i
  have hdvd := hn i
  by_cases h0 : (∑ j ∈ rayOrbitFinset fan i, n j) = 0
  · exact Or.inl h0
  · exact Or.inr (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hdvd)

private lemma singleRayVec_mem_darmon {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) {m : R → ℕ}
    (hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i) (i₀ : R) :
    singleRayVec i₀ (m i₀) ∈ darmonMultiplicitySet fan m := by
  intro i
  change m i ∣ ∑ j ∈ rayOrbitFinset fan i, singleRayVec i₀ (m i₀) j
  by_cases hi₀ : i₀ ∈ rayOrbitFinset fan i
  · have hsum : ∑ j ∈ rayOrbitFinset fan i, singleRayVec i₀ (m i₀) j = m i₀ := by
      simp [singleRayVec, hi₀]
    rw [hsum]
    simp only [rayOrbitFinset, mem_filter, mem_univ, true_and] at hi₀
    rcases hi₀ with ⟨σ, rfl⟩
    rw [hm_gal σ i]
  · have hsum : ∑ j ∈ rayOrbitFinset fan i, singleRayVec i₀ (m i₀) j = 0 := by
      simp [singleRayVec, hi₀]
    rw [hsum]
    exact dvd_zero _

private lemma campana_weight_ge_one {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) {m : R → ℕ}
    (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i)
    {n : R → ℕ} (hn : n ∈ campanaMultiplicitySet fan m) (hne : n ≠ 0) :
    (1 : ℚ) ≤ ∑ i : R, (n i : ℚ) / (m i : ℚ) := by
  have hex : ∃ i₀ : R, n i₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext h)
  rcases hex with ⟨i₀, hi₀⟩
  have hpos_sum : 0 < ∑ j ∈ rayOrbitFinset fan i₀, n j :=
    Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨i₀, self_mem_rayOrbitFinset fan i₀, Nat.pos_of_ne_zero hi₀⟩
  have hge_m : m i₀ ≤ ∑ j ∈ rayOrbitFinset fan i₀, n j := by
    rcases hn i₀ with h0 | hle
    · exact absurd h0 hpos_sum.ne'
    · exact hle
  have hmi₀_pos : (0 : ℚ) < (m i₀ : ℚ) := Nat.cast_pos.mpr (hm_pos i₀)
  have horb_eq :
      ∑ j ∈ rayOrbitFinset fan i₀, (n j : ℚ) / (m j : ℚ) =
        ((∑ j ∈ rayOrbitFinset fan i₀, n j : ℕ) : ℚ) / (m i₀ : ℚ) := by
    rw [Nat.cast_sum, Finset.sum_div]
    refine sum_congr rfl fun j hj => ?_
    simp only [rayOrbitFinset, mem_filter, mem_univ, true_and] at hj
    rcases hj with ⟨σ, rfl⟩
    rw [hm_gal σ i₀]
  have horb_ge : (1 : ℚ) ≤ ∑ j ∈ rayOrbitFinset fan i₀, (n j : ℚ) / (m j : ℚ) := by
    rw [horb_eq, one_le_div hmi₀_pos]
    exact_mod_cast hge_m
  exact horb_ge.trans (Finset.sum_le_univ_sum_of_nonneg fun j => by positivity)

private lemma campanaMultiplicitySet_quasiCampana {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) {m : R → ℕ}
    (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i) :
    QuasiCampanaMultiplicitySet fan m (campanaMultiplicitySet fan m) where
  zero_mem _ := Or.inl (by simp)
  galois_invariant σ {n} hn i := by
    change (∑ j ∈ rayOrbitFinset fan i, n (fan.rayAct σ⁻¹ j)) = 0 ∨
      m i ≤ ∑ j ∈ rayOrbitFinset fan i, n (fan.rayAct σ⁻¹ j)
    rw [sum_rayOrbitFinset_translate fan σ n i, ← hm_gal σ⁻¹ i]
    exact hn (fan.rayAct σ⁻¹ i)
  single_ray_mem i₀ := darmon_subset_campana fan m (singleRayVec_mem_darmon fan hm_gal i₀)
  weight_ge_one hn hne := campana_weight_ge_one fan hm_pos hm_gal hn hne

private lemma darmonMultiplicitySet_quasiCampana {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) {m : R → ℕ}
    (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i) :
    QuasiCampanaMultiplicitySet fan m (darmonMultiplicitySet fan m) where
  zero_mem _ := by simp
  galois_invariant σ {n} hn i := by
    change m i ∣ ∑ j ∈ rayOrbitFinset fan i, n (fan.rayAct σ⁻¹ j)
    rw [sum_rayOrbitFinset_translate fan σ n i, ← hm_gal σ⁻¹ i]
    exact hn (fan.rayAct σ⁻¹ i)
  single_ray_mem i₀ := singleRayVec_mem_darmon fan hm_gal i₀
  weight_ge_one hn hne :=
    campana_weight_ge_one fan hm_pos hm_gal (darmon_subset_campana fan m hn) hne

private lemma weakCampanaMultiplicitySet_quasiCampana
    {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) {m : R → ℕ}
    (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i) :
    QuasiCampanaMultiplicitySet fan m (weakCampanaMultiplicitySet m) where
  zero_mem := Or.inl fun _ _ => rfl
  galois_invariant σ {n} hn := by
    rcases hn with hzero | hge
    · exact Or.inl fun i hmi => hzero (fan.rayAct σ⁻¹ i) (by rwa [hm_gal σ⁻¹ i])
    · refine Or.inr (hge.trans_eq ?_)
      symm
      refine Finset.sum_equiv (fan.rayAct σ⁻¹) (fun i => ?_) (fun i _ => ?_)
      · simp only [mem_filter, mem_univ, true_and]
        change m i ≠ 1 ↔ m (fan.rayAct σ⁻¹ i) ≠ 1
        rw [hm_gal σ⁻¹ i]
      · change (n (fan.rayAct σ⁻¹ i) : ℚ) / (m i : ℚ) =
          (n (fan.rayAct σ⁻¹ i) : ℚ) / (m (fan.rayAct σ⁻¹ i) : ℚ)
        rw [hm_gal σ⁻¹ i]
  single_ray_mem i₀ := by
    by_cases h1 : m i₀ = 1
    · refine Or.inl fun j hj => ?_
      have hne : j ≠ i₀ := fun h => hj (h ▸ h1)
      simp [singleRayVec, hne]
    · refine Or.inr ?_
      have hi₀_mem : i₀ ∈ univ.filter (fun i => m i ≠ 1) := by simp [h1]
      have hpos : (0 : ℚ) < (m i₀ : ℚ) := Nat.cast_pos.mpr (hm_pos i₀)
      have hterm : ((singleRayVec i₀ (m i₀) i₀ : ℕ) : ℚ) / (m i₀ : ℚ) = 1 := by
        simp [singleRayVec, div_self hpos.ne']
      calc
        (1 : ℚ) = ((singleRayVec i₀ (m i₀) i₀ : ℕ) : ℚ) / (m i₀ : ℚ) := hterm.symm
        _ ≤ ∑ i ∈ univ.filter (fun i => m i ≠ 1),
              ((singleRayVec i₀ (m i₀) i : ℕ) : ℚ) / (m i : ℚ) :=
            Finset.single_le_sum
              (f := fun i => ((singleRayVec i₀ (m i₀) i : ℕ) : ℚ) / (m i : ℚ))
              (fun _ _ => by positivity) hi₀_mem
  weight_ge_one {n} hn hne := by
    rcases hn with hzero | hge
    · have hex : ∃ i₀ : R, n i₀ ≠ 0 := by
        by_contra h
        push Not at h
        exact hne (funext h)
      rcases hex with ⟨i₀, hi₀⟩
      have hm1 : m i₀ = 1 := by
        by_contra hne1
        exact hi₀ (hzero i₀ hne1)
      have h1 : (1 : ℚ) ≤ (n i₀ : ℚ) / (m i₀ : ℚ) := by
        rw [hm1, Nat.cast_one, div_one]
        exact_mod_cast Nat.pos_of_ne_zero hi₀
      exact h1.trans (Finset.single_le_sum
        (f := fun i => (n i : ℚ) / (m i : ℚ))
        (fun _ _ => by positivity) (mem_univ i₀))
    · exact hge.trans (Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity)

private lemma singleOrbitCritical_subset_darmon {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) {m : R → ℕ}
    (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i)
    {n : R → ℕ} (hn : IsSingleOrbitCriticalVec fan m n) :
    n ∈ darmonMultiplicitySet fan m := by
  rcases hn with ⟨_, hsum1, _, i₀, hsupp⟩
  have hout : ∀ j ∉ rayOrbitFinset fan i₀, n j = 0 := by
    intro j hj
    by_contra hnj
    apply hj
    simp only [rayOrbitFinset, mem_filter, mem_univ, true_and]
    exact hsupp j hnj
  have horb_sum : ∑ j ∈ rayOrbitFinset fan i₀, n j = m i₀ := by
    have hq : ((∑ j ∈ rayOrbitFinset fan i₀, n j : ℕ) : ℚ) / (m i₀ : ℚ) = 1 := by
      rw [← hsum1]
      have hsplit :
          ∑ j ∈ rayOrbitFinset fan i₀, (n j : ℚ) / (m j : ℚ) =
            ∑ j : R, (n j : ℚ) / (m j : ℚ) := by
        refine sum_subset (subset_univ _) fun j _ hj => ?_
        simp [hout j hj]
      rw [← hsplit, Nat.cast_sum, Finset.sum_div]
      refine sum_congr rfl fun j hj => ?_
      simp only [rayOrbitFinset, mem_filter, mem_univ, true_and] at hj
      rcases hj with ⟨σ, rfl⟩
      rw [hm_gal σ i₀]
    have hm_ne : (m i₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp (hm_pos i₀))
    have hq' : ((∑ j ∈ rayOrbitFinset fan i₀, n j : ℕ) : ℚ) = (m i₀ : ℚ) :=
      (div_eq_one_iff_eq hm_ne).mp hq
    exact_mod_cast hq'
  intro i
  change m i ∣ ∑ j ∈ rayOrbitFinset fan i, n j
  by_cases hi : i ∈ rayOrbitFinset fan i₀
  · rw [rayOrbitFinset_eq_of_mem fan hi, horb_sum]
    simp only [rayOrbitFinset, mem_filter, mem_univ, true_and] at hi
    rcases hi with ⟨σ, rfl⟩
    rw [hm_gal σ i₀]
  · have hdisj : ∀ j ∈ rayOrbitFinset fan i, n j = 0 := by
      intro j hj
      apply hout j
      intro hj₀
      have heq := (rayOrbitFinset_eq_of_mem fan hj).symm.trans (rayOrbitFinset_eq_of_mem fan hj₀)
      exact hi (heq ▸ self_mem_rayOrbitFinset fan i)
    rw [Finset.sum_eq_zero hdisj]
    exact dvd_zero _

private lemma isCriticalMultiRayVec_campana_iff {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) {m : R → ℕ}
    (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i) (n : R → ℕ) :
    IsCriticalMultiRayVec fan m (campanaMultiplicitySet fan m) n ↔
      IsSingleOrbitCriticalVec fan m n := by
  constructor
  · rintro ⟨hmem, hfan, hsum1, hne_single⟩
    refine ⟨hfan, hsum1, hne_single, ?_⟩
    have hex : ∃ i₀ : R, n i₀ ≠ 0 := by
      by_contra h
      push Not at h
      have : (∑ i : R, (n i : ℚ) / (m i : ℚ)) = 0 := by simp [h]
      linarith
    rcases hex with ⟨i₀, hi₀⟩
    refine ⟨i₀, fun j hj => ?_⟩
    have hpos_sum : 0 < ∑ k ∈ rayOrbitFinset fan i₀, n k :=
      Finset.sum_pos' (fun _ _ => Nat.zero_le _)
        ⟨i₀, self_mem_rayOrbitFinset fan i₀, Nat.pos_of_ne_zero hi₀⟩
    have hge_m : m i₀ ≤ ∑ k ∈ rayOrbitFinset fan i₀, n k := by
      rcases hmem i₀ with h0 | hle
      · exact absurd h0 hpos_sum.ne'
      · exact hle
    have hmi₀_pos : (0 : ℚ) < (m i₀ : ℚ) := Nat.cast_pos.mpr (hm_pos i₀)
    have horb_ge : (1 : ℚ) ≤ ∑ k ∈ rayOrbitFinset fan i₀, (n k : ℚ) / (m k : ℚ) := by
      have horb_eq :
          ∑ k ∈ rayOrbitFinset fan i₀, (n k : ℚ) / (m k : ℚ) =
            ((∑ k ∈ rayOrbitFinset fan i₀, n k : ℕ) : ℚ) / (m i₀ : ℚ) := by
        rw [Nat.cast_sum, Finset.sum_div]
        refine sum_congr rfl fun k hk => ?_
        simp only [rayOrbitFinset, mem_filter, mem_univ, true_and] at hk
        rcases hk with ⟨σ, rfl⟩
        rw [hm_gal σ i₀]
      rw [horb_eq, one_le_div hmi₀_pos]
      exact_mod_cast hge_m
    have hsdiff := Finset.sum_sdiff (subset_univ (rayOrbitFinset fan i₀))
      (f := fun k : R => (n k : ℚ) / (m k : ℚ))
    have hcomp_zero : ∑ k ∈ univ \ rayOrbitFinset fan i₀, (n k : ℚ) / (m k : ℚ) = 0 := by
      have hnonneg : 0 ≤ ∑ k ∈ univ \ rayOrbitFinset fan i₀, (n k : ℚ) / (m k : ℚ) :=
        Finset.sum_nonneg fun _ _ => by positivity
      linarith
    have hj_mem : j ∈ rayOrbitFinset fan i₀ := by
      by_contra hj_not
      have hj_sdiff : j ∈ univ \ rayOrbitFinset fan i₀ := mem_sdiff.mpr ⟨mem_univ j, hj_not⟩
      have hterm0 : (n j : ℚ) / (m j : ℚ) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).mp hcomp_zero j hj_sdiff
      have hmj_pos : (0 : ℚ) < (m j : ℚ) := Nat.cast_pos.mpr (hm_pos j)
      have hnj0 : (n j : ℚ) = 0 := (div_eq_zero_iff.mp hterm0).resolve_right hmj_pos.ne'
      exact hj (by exact_mod_cast hnj0)
    simpa [rayOrbitFinset] using hj_mem
  · intro h
    exact ⟨darmon_subset_campana fan m (singleOrbitCritical_subset_darmon fan hm_pos hm_gal h),
      h.1, h.2.1, h.2.2.1⟩

private lemma isCriticalMultiRayVec_darmon_iff {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) {m : R → ℕ}
    (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i) (n : R → ℕ) :
    IsCriticalMultiRayVec fan m (darmonMultiplicitySet fan m) n ↔
      IsSingleOrbitCriticalVec fan m n := by
  constructor
  · intro h
    exact (isCriticalMultiRayVec_campana_iff fan hm_pos hm_gal n).mp
      ⟨darmon_subset_campana fan m h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  · intro h
    exact ⟨singleOrbitCritical_subset_darmon fan hm_pos hm_gal h, h.1, h.2.1, h.2.2.1⟩

private lemma isCriticalMultiRayVec_weakCampana_iff
    {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) {m : R → ℕ}
    (hm_pos : ∀ i : R, 1 ≤ m i) (n : R → ℕ) :
    IsCriticalMultiRayVec fan m (weakCampanaMultiplicitySet m) n ↔
      IsAllCriticalVec fan m n := by
  constructor
  · rintro ⟨_, hfan, hsum1, hne⟩
    exact ⟨hfan, hsum1, hne⟩
  · rintro ⟨hfan, hsum1, hne⟩
    refine ⟨Or.inr ?_, hfan, hsum1, hne⟩
    have hzero_on_one : ∀ i : R, m i = 1 → n i = 0 := by
      intro i₀ hmi₀
      by_contra hni₀
      have hge1 : 1 ≤ n i₀ := Nat.pos_of_ne_zero hni₀
      have hterm_ge : (1 : ℚ) ≤ (n i₀ : ℚ) / (m i₀ : ℚ) := by
        rw [hmi₀, Nat.cast_one, div_one]
        exact_mod_cast hge1
      have hsdiff := Finset.sum_sdiff (subset_univ ({i₀} : Finset R))
        (f := fun j : R => (n j : ℚ) / (m j : ℚ))
      simp only [sum_singleton] at hsdiff
      have hrest_nonneg : 0 ≤ ∑ j ∈ univ \ {i₀}, (n j : ℚ) / (m j : ℚ) :=
        Finset.sum_nonneg fun _ _ => by positivity
      have hterm_eq1 : (n i₀ : ℚ) / (m i₀ : ℚ) = 1 := by linarith
      have hrest_eq0 : ∑ j ∈ univ \ {i₀}, (n j : ℚ) / (m j : ℚ) = 0 := by linarith
      have hni₀_eq1 : n i₀ = m i₀ := by
        rw [hmi₀] at hterm_eq1 ⊢
        simp only [Nat.cast_one, div_one] at hterm_eq1
        exact_mod_cast hterm_eq1
      apply hne i₀
      ext j
      by_cases hj : j = i₀
      · subst hj
        simp [singleRayVec, hni₀_eq1]
      · have hj_mem : j ∈ univ \ {i₀} := by simp [hj]
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).mp hrest_eq0 j hj_mem
        have hmj_pos : (0 : ℚ) < (m j : ℚ) := Nat.cast_pos.mpr (hm_pos j)
        have hnj0 : (n j : ℚ) = 0 := (div_eq_zero_iff.mp h0).resolve_right hmj_pos.ne'
        have hnj : n j = 0 := by exact_mod_cast hnj0
        simp [singleRayVec, hj, hnj]
    have hsum_eq :
        ∑ i ∈ univ.filter (fun i => m i ≠ 1), (n i : ℚ) / (m i : ℚ) =
          ∑ i : R, (n i : ℚ) / (m i : ℚ) := by
      refine sum_subset (subset_univ _) fun i _ hi => ?_
      simp only [mem_filter, mem_univ, true_and, not_not] at hi
      simp [hzero_on_one i hi]
    rw [hsum_eq, hsum1]

private lemma tendsto_ratio_of_log_poly_power_saving
    {f : ℝ → ℝ} {P : Polynomial ℝ} {δ C : ℝ}
    (hc : 0 < P.leadingCoeff) (hδ : 0 < δ) (hC : 0 < C)
    (hbound : ∀ ⦃B : ℝ⦄, 2 ≤ B →
      |f B - B * P.eval (Real.log B)| ≤ C * B ^ (1 - δ)) :
    Tendsto
      (fun B : ℝ =>
        f B / (P.leadingCoeff * B * (Real.log B) ^ P.natDegree))
      atTop (𝓝 1) := by
  set c := P.leadingCoeff
  set n := P.natDegree
  have hc_ne : c ≠ 0 := hc.ne'
  have herr : Tendsto
      (fun B : ℝ =>
        (f B - B * P.eval (Real.log B)) / (c * B * (Real.log B) ^ n))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hupper : Tendsto (fun B : ℝ => (C / c) * B ^ (-δ)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop hδ).const_mul (C / c)
    refine squeeze_zero_norm' ?_ hupper
    filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (Real.exp 1)] with B hB2 hBe
    have hB_pos : 0 < B := lt_of_lt_of_le two_pos hB2
    have hlog1 : 1 ≤ Real.log B := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) hBe
    have hlogn1 : 1 ≤ (Real.log B) ^ n := one_le_pow₀ hlog1
    have hden_pos : 0 < c * B * (Real.log B) ^ n :=
      mul_pos (mul_pos hc hB_pos) (zero_lt_one.trans_le hlogn1)
    rw [norm_norm, Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
    have hden_ge : c * B ≤ c * B * (Real.log B) ^ n :=
      le_mul_of_one_le_right (mul_pos hc hB_pos).le hlogn1
    calc
      |f B - B * P.eval (Real.log B)| / (c * B * (Real.log B) ^ n)
        ≤ (C * B ^ (1 - δ)) / (c * B * (Real.log B) ^ n) :=
          div_le_div_of_nonneg_right (hbound hB2) hden_pos.le
      _ ≤ (C * B ^ (1 - δ)) / (c * B) :=
          div_le_div_of_nonneg_left (mul_nonneg hC.le (Real.rpow_nonneg hB_pos.le _))
            (mul_pos hc hB_pos) hden_ge
      _ = (C / c) * (B ^ (1 - δ) / B ^ (1 : ℝ)) := by
          rw [Real.rpow_one]
          ring
      _ = (C / c) * B ^ (-δ) := by
          rw [← Real.rpow_sub hB_pos]
          ring_nf
  have hpoly_L : Tendsto (fun L : ℝ => P.eval L / (c * L ^ n)) atTop (𝓝 1) := by
    have hlow : Tendsto
        (fun L : ℝ => ∑ i ∈ range n, (P.coeff i / c) * (1 / L) ^ (n - i))
        atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∑ _ ∈ range n, (0 : ℝ) by simp]
      exact tendsto_finsetSum (range n) fun i hi => by
        have hni : n - i ≠ 0 := Nat.sub_ne_zero_of_lt (mem_range.mp hi)
        have hinv : Tendsto (fun L : ℝ => (1 / L) ^ (n - i)) atTop (𝓝 0) := by
          simpa only [one_div, zero_pow hni] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow (n - i)
        simpa only [mul_zero] using hinv.const_mul (P.coeff i / c)
    have hsum1 : Tendsto
        (fun L : ℝ => (∑ i ∈ range n, (P.coeff i / c) * (1 / L) ^ (n - i)) + 1)
        atTop (𝓝 1) := by
      simpa using hlow.add_const (1 : ℝ)
    refine hsum1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    have hL_ne : L ≠ 0 := hL.ne'
    have hLn_ne : L ^ n ≠ 0 := pow_ne_zero n hL_ne
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ]
    have hlead : P.coeff n = c := rfl
    rw [hlead, add_div, div_self (mul_ne_zero hc_ne hLn_ne), Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hle : i ≤ n := (mem_range.mp hi).le
    have hpow_split : L ^ n = L ^ i * L ^ (n - i) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    rw [hpow_split, one_div, inv_pow]
    have hLi_ne : L ^ i ≠ 0 := pow_ne_zero i hL_ne
    have hLni_ne : L ^ (n - i) ≠ 0 := pow_ne_zero (n - i) hL_ne
    field_simp [hc_ne, hLi_ne, hLni_ne]
  have hpoly : Tendsto (fun B : ℝ => P.eval (Real.log B) / (c * (Real.log B) ^ n))
      atTop (𝓝 1) :=
    hpoly_L.comp Real.tendsto_log_atTop
  have hcomb : Tendsto
      (fun B : ℝ =>
        (f B - B * P.eval (Real.log B)) / (c * B * (Real.log B) ^ n) +
          P.eval (Real.log B) / (c * (Real.log B) ^ n))
      atTop (𝓝 1) := by
    simpa using herr.add hpoly
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with B hB1
  have hB_ne : B ≠ 0 := (zero_lt_one.trans hB1).ne'
  have hlog_ne : Real.log B ≠ 0 := (Real.log_pos hB1).ne'
  have hlogn_ne : (Real.log B) ^ n ≠ 0 := pow_ne_zero n hlog_ne
  field_simp [hc_ne, hB_ne, hlogn_ne]
  ring

/-! ## 4. Headline Asymptotic Theorems for Quasi-Campana, Campana, Darmon, and Weak Campana Points -/

/-- **Power-Saving Log-Manin Asymptotics and Exponents for Quasi-Campana `𝓜`-Points of Anisotropic
Algebraic Tori** (established combinatorially across all smooth complete `Gal(E/K)`-equivariant fans
`Σ` with nef log-anticanonical support function `H_{Σ, m}`, and proving the asymptotic and
`(a, b)`-exponent portion of Moerman, `arXiv:2512.07654v3` (Feb 2026), Conjecture 1.4 and
Proposition 6.10, with a full log-polynomial and power-saving refinement, on every smooth complete
log-nef toric `K`-variety `X_Σ` descending effectively from `X_{Σ, E}` under Huruguen,
`arXiv:0912.0676`, Theorem 1.22—in particular on all smooth projective log-nef equivariant
compactifications `X_Σ` of `K`-anisotropic algebraic tori `T` over arbitrary number fields `K`,
with respect to the Batyrev–Tschinkel log-anticanonical toric height `H_{Σ, m}`):

For every Galois extension `E / K` of number fields, every positive-dimensional `K`-anisotropic
algebraic torus `T` split by `E` with character lattice `M` (`IsAnisotropicTorus ρ`), every smooth
complete `Gal(E/K)`-equivariant fan `Σ` (`[Nonempty R]`), every `Gal(E/K)`-invariant positive
orbifold weight vector `m : R → ℕ` (`m_i ≥ 1`) whose log-anticanonical support function is
subadditive (`IsLogAnticanonicalNef Σ m`), every quasi-Campana multiplicity set `M_mult ⊆ ℕ^R`
(`QuasiCampanaMultiplicitySet Σ m M_mult`, not required to be a monoid), and every finite set of
places `S` of `K` containing `toricBadPlaces K E`:
1. *(Auxiliary invariants and finiteness)* The `Gal(E/K)`-invariant toric Picard rank equals the
   number of `Gal(E/K)`-orbits of boundary rays (`toricPicardRank Σ = rayOrbitCount Σ`), and
   `logAnticanonicalHeight Σ m` satisfies Northcott finiteness on `T(K)`.
2. *(Main power-saving asymptotic)* There exist a real polynomial `P ∈ ℝ[X]` of exact degree
   `moermanLogExponent Σ m M_mult - 1` with strictly positive leading coefficient
   `P.leadingCoeff > 0` and constants `δ > 0`, `C > 0` such that for all `B ≥ 2`,
   `|toricMPointCount Σ m M_mult S B - B · P(log B)| ≤ C · B^{1 - δ}`
   on `T(K)` (giving `T(K) = (X_Σ \ D_Σ)(K)`, corresponding to the thin boundary subset
   `Z = D_Σ(K)` in Conjecture 1.4, whenever `Σ` satisfies effective Galois descent to `X_Σ`). Both
   `P.leadingCoeff > 0` and `δ > 0` are existential (no explicit value for `δ` or identification of
   `P.leadingCoeff` with Moerman's conjectural Tamagawa-measure constant formula in §8 is asserted). -/
theorem anisotropic_toric_quasi_campana_manin_power_saving_impl
    {K E M R : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [AddCommGroup M]
    (ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)) (h_aniso : IsAnisotropicTorus ρ)
    [Fintype R] [DecidableEq R] [Nonempty R]
    (fan : SmoothCompleteToricFan M ρ R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i)
    (h_nef : IsLogAnticanonicalNef fan m)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaMultiplicitySet fan m M_mult)
    {S : Set (Place K)} (hS_fin : S.Finite) (hS_bad : toricBadPlaces K E ⊆ S) :
    toricPicardRank fan = rayOrbitCount fan ∧
    (∀ B : ℝ, {t : TorusPoint K E M ρ | logAnticanonicalHeight fan m t ≤ B}.Finite) ∧
    ∃ (P : Polynomial ℝ) (δ C : ℝ),
      P.natDegree = moermanLogExponent fan m M_mult - 1 ∧
      0 < P.leadingCoeff ∧
      0 < δ ∧
      0 < C ∧
      ∀ ⦃B : ℝ⦄, 2 ≤ B →
        |(toricMPointCount fan m M_mult S B : ℝ) - B * P.eval (Real.log B)| ≤
          C * B ^ (1 - δ) := by
  refine ⟨toricPicardRank_eq_rayOrbitCount h_aniso fan,
    finite_logAnticanonicalHeight_le fan hm_pos, ?_⟩
  obtain ⟨P, δ, C, hdeg, hc, hδ, hC, hbound⟩ :=
    toric_m_point_tauberian_power_saving h_aniso fan hm_pos hm_gal h_nef hM hS_fin hS_bad
  refine ⟨P, δ, C, ?_, hc, hδ, hC, hbound⟩
  unfold moermanLogExponent
  rwa [toricPicardRank_eq_rayOrbitCount h_aniso fan]

/-- **Leading-Term Log-Manin Asymptotic Corollary for Quasi-Campana `𝓜`-Points on Smooth Complete
Log-Nef Compactifications of Anisotropic Algebraic Tori** (proving the asymptotic and
`(a, b)`-exponent portion of Moerman, `arXiv:2512.07654v3`, Conjecture 1.4 & Proposition 6.10, for
the log-anticanonical class `-K_{X_Σ} - D_{Σ, m}` equipped with the Batyrev–Tschinkel toric height
`H_{Σ, m}`, without asserting Moerman's §8 Tamagawa-measure constant identification):
`toricMPointCount Σ m M_mult S B ∼ c B (log B)^{moermanLogExponent Σ m M_mult - 1}` as `B → ∞`
for some existential constant `c > 0`. -/
theorem anisotropic_toric_quasi_campana_manin_asymptotic_impl
    {K E M R : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [AddCommGroup M]
    (ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)) (h_aniso : IsAnisotropicTorus ρ)
    [Fintype R] [DecidableEq R] [Nonempty R]
    (fan : SmoothCompleteToricFan M ρ R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i)
    (h_nef : IsLogAnticanonicalNef fan m)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaMultiplicitySet fan m M_mult)
    {S : Set (Place K)} (hS_fin : S.Finite) (hS_bad : toricBadPlaces K E ⊆ S) :
    ∃ c : ℝ, 0 < c ∧
      Tendsto
        (fun B : ℝ =>
          (toricMPointCount fan m M_mult S B : ℝ) /
            (c * B * (Real.log B) ^ (moermanLogExponent fan m M_mult - 1)))
        atTop (𝓝 1) := by
  obtain ⟨_, _, P, δ, C, hdeg, hc, hδ, hC, hbound⟩ :=
    anisotropic_toric_quasi_campana_manin_power_saving_impl
      ρ h_aniso fan hm_pos hm_gal h_nef hM hS_fin hS_bad
  refine ⟨P.leadingCoeff, hc, ?_⟩
  rw [← hdeg]
  exact tendsto_ratio_of_log_poly_power_saving hc hδ hC hbound

/-- **Specialization Corollary: Power-Saving Manin Asymptotic for Ordinary Campana Points on
Non-Split Anisotropic Toric Orbifolds** (establishing the asymptotic and `(a, b)`-exponent portion
of Moerman, `arXiv:2512.07654v3`, Conjecture 1.4 & Theorem 1.7, with respect to the
Batyrev–Tschinkel log-anticanonical toric height `H_{Σ, m}`, for ordinary Campana `𝒪_{K, S}`-points
on `(X_Σ, D_{Σ, m})` without Shute–Streeter's boundary-smoothness restriction `ℬ' = ∅`, and
leaving Moerman's §8 Tamagawa-measure formula for the leading constant outside scope):
the logarithmic exponent equals `toricPicardRank Σ + singleOrbitCriticalOrbitCount Σ m`
(`rank Pic(X_Σ) + #(ℬ' / G)`), and the counting function on `T(K)` satisfies
`B P(log B) + O(B^{1 - δ})` with `deg P = toricPicardRank Σ + singleOrbitCriticalOrbitCount Σ m - 1`
and existential `P.leadingCoeff > 0`, `δ > 0`. -/
theorem anisotropic_toric_campana_manin_power_saving_impl
    {K E M R : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [AddCommGroup M]
    (ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)) (h_aniso : IsAnisotropicTorus ρ)
    [Fintype R] [DecidableEq R] [Nonempty R]
    (fan : SmoothCompleteToricFan M ρ R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i)
    (h_nef : IsLogAnticanonicalNef fan m)
    {S : Set (Place K)} (hS_fin : S.Finite) (hS_bad : toricBadPlaces K E ⊆ S) :
    moermanLogExponent fan m (campanaMultiplicitySet fan m) =
      toricPicardRank fan + singleOrbitCriticalOrbitCount fan m ∧
    ∃ (P : Polynomial ℝ) (δ C : ℝ),
      P.natDegree = toricPicardRank fan + singleOrbitCriticalOrbitCount fan m - 1 ∧
      0 < P.leadingCoeff ∧
      0 < δ ∧
      0 < C ∧
      ∀ ⦃B : ℝ⦄, 2 ≤ B →
        |(toricMPointCount fan m (campanaMultiplicitySet fan m) S B : ℝ) -
            B * P.eval (Real.log B)| ≤
          C * B ^ (1 - δ) := by
  have hset : {n : R → ℕ | IsCriticalMultiRayVec fan m (campanaMultiplicitySet fan m) n} =
      {n : R → ℕ | IsSingleOrbitCriticalVec fan m n} := by
    ext n
    exact isCriticalMultiRayVec_campana_iff fan hm_pos hm_gal n
  have hexp : moermanLogExponent fan m (campanaMultiplicitySet fan m) =
      toricPicardRank fan + singleOrbitCriticalOrbitCount fan m := by
    unfold moermanLogExponent criticalMultiRayOrbitCount singleOrbitCriticalOrbitCount
    rw [hset]
  refine ⟨hexp, ?_⟩
  obtain ⟨_, _, P, δ, C, hdeg, hc, hδ, hC, hbound⟩ :=
    anisotropic_toric_quasi_campana_manin_power_saving_impl ρ h_aniso fan hm_pos hm_gal h_nef
      (campanaMultiplicitySet_quasiCampana fan hm_pos hm_gal) hS_fin hS_bad
  rw [hexp] at hdeg
  exact ⟨P, δ, C, hdeg, hc, hδ, hC, hbound⟩

/-- **Specialization Corollary: Power-Saving Manin Asymptotic for Ordinary Darmon Points (Integral
Points on Non-Split Toric Root Stacks `(X_Σ, ᵐ√D_Σ)`)** (establishing the asymptotic and
`(a, b)`-exponent portion of Moerman, `arXiv:2512.07654v3`, Conjecture 1.4 & Theorem 1.7, with
respect to the Batyrev–Tschinkel log-anticanonical toric height `H_{Σ, m}`, for ordinary Darmon
`𝒪_{K, S}`-points on `(X_Σ, D_{Σ, m})` without Shute–Streeter's boundary-smoothness restriction
`ℬ' = ∅`, and leaving Moerman's §8 Tamagawa-measure formula for the leading constant outside
scope):
the logarithmic exponent equals `toricPicardRank Σ + singleOrbitCriticalOrbitCount Σ m`
(`rank Pic(X_Σ) + #(ℬ' / G)`), and the counting function on `T(K)` satisfies
`B P(log B) + O(B^{1 - δ})` with `deg P = toricPicardRank Σ + singleOrbitCriticalOrbitCount Σ m - 1`
and existential `P.leadingCoeff > 0`, `δ > 0`. -/
theorem anisotropic_toric_darmon_manin_power_saving_impl
    {K E M R : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [AddCommGroup M]
    (ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)) (h_aniso : IsAnisotropicTorus ρ)
    [Fintype R] [DecidableEq R] [Nonempty R]
    (fan : SmoothCompleteToricFan M ρ R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i)
    (h_nef : IsLogAnticanonicalNef fan m)
    {S : Set (Place K)} (hS_fin : S.Finite) (hS_bad : toricBadPlaces K E ⊆ S) :
    moermanLogExponent fan m (darmonMultiplicitySet fan m) =
      toricPicardRank fan + singleOrbitCriticalOrbitCount fan m ∧
    ∃ (P : Polynomial ℝ) (δ C : ℝ),
      P.natDegree = toricPicardRank fan + singleOrbitCriticalOrbitCount fan m - 1 ∧
      0 < P.leadingCoeff ∧
      0 < δ ∧
      0 < C ∧
      ∀ ⦃B : ℝ⦄, 2 ≤ B →
        |(toricMPointCount fan m (darmonMultiplicitySet fan m) S B : ℝ) -
            B * P.eval (Real.log B)| ≤
          C * B ^ (1 - δ) := by
  have hset : {n : R → ℕ | IsCriticalMultiRayVec fan m (darmonMultiplicitySet fan m) n} =
      {n : R → ℕ | IsSingleOrbitCriticalVec fan m n} := by
    ext n
    exact isCriticalMultiRayVec_darmon_iff fan hm_pos hm_gal n
  have hexp : moermanLogExponent fan m (darmonMultiplicitySet fan m) =
      toricPicardRank fan + singleOrbitCriticalOrbitCount fan m := by
    unfold moermanLogExponent criticalMultiRayOrbitCount singleOrbitCriticalOrbitCount
    rw [hset]
  refine ⟨hexp, ?_⟩
  obtain ⟨_, _, P, δ, C, hdeg, hc, hδ, hC, hbound⟩ :=
    anisotropic_toric_quasi_campana_manin_power_saving_impl ρ h_aniso fan hm_pos hm_gal h_nef
      (darmonMultiplicitySet_quasiCampana fan hm_pos hm_gal) hS_fin hS_bad
  rw [hexp] at hdeg
  exact ⟨P, δ, C, hdeg, hc, hδ, hC, hbound⟩

/-- **Specialization Corollary: Power-Saving Manin Asymptotic for Weak Campana Points on Smooth
Complete Log-Nef Compactifications of Anisotropic Algebraic Tori** (establishing the asymptotic and
`(a, b)`-exponent portion of Moerman, `arXiv:2512.07654v3`, Conjecture 1.4 & Theorem 1.7, with
respect to the Batyrev–Tschinkel log-anticanonical toric height `H_{Σ, m}`, for weak Campana
`𝒪_{K, S}`-points on `(X_Σ, D_{Σ, m})`, and leaving Moerman's §8 Tamagawa-measure formula for the
leading constant outside scope):
the logarithmic exponent equals `toricPicardRank Σ + allCriticalOrbitCount Σ m`
(`rank Pic(X_Σ) + #(ℬ / G)`), and the counting function on `T(K)` satisfies
`B P(log B) + O(B^{1 - δ})` with `deg P = toricPicardRank Σ + allCriticalOrbitCount Σ m - 1` and
existential `P.leadingCoeff > 0`, `δ > 0`. -/
theorem anisotropic_toric_weak_campana_manin_power_saving_impl
    {K E M R : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [AddCommGroup M]
    (ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)) (h_aniso : IsAnisotropicTorus ρ)
    [Fintype R] [DecidableEq R] [Nonempty R]
    (fan : SmoothCompleteToricFan M ρ R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i)
    (h_nef : IsLogAnticanonicalNef fan m)
    {S : Set (Place K)} (hS_fin : S.Finite) (hS_bad : toricBadPlaces K E ⊆ S) :
    moermanLogExponent fan m (weakCampanaMultiplicitySet m) =
      toricPicardRank fan + allCriticalOrbitCount fan m ∧
    ∃ (P : Polynomial ℝ) (δ C : ℝ),
      P.natDegree = toricPicardRank fan + allCriticalOrbitCount fan m - 1 ∧
      0 < P.leadingCoeff ∧
      0 < δ ∧
      0 < C ∧
      ∀ ⦃B : ℝ⦄, 2 ≤ B →
        |(toricMPointCount fan m (weakCampanaMultiplicitySet m) S B : ℝ) -
            B * P.eval (Real.log B)| ≤
          C * B ^ (1 - δ) := by
  have hset : {n : R → ℕ | IsCriticalMultiRayVec fan m (weakCampanaMultiplicitySet m) n} =
      {n : R → ℕ | IsAllCriticalVec fan m n} := by
    ext n
    exact isCriticalMultiRayVec_weakCampana_iff fan hm_pos n
  have hexp : moermanLogExponent fan m (weakCampanaMultiplicitySet m) =
      toricPicardRank fan + allCriticalOrbitCount fan m := by
    unfold moermanLogExponent criticalMultiRayOrbitCount allCriticalOrbitCount
    rw [hset]
  refine ⟨hexp, ?_⟩
  obtain ⟨_, _, P, δ, C, hdeg, hc, hδ, hC, hbound⟩ :=
    anisotropic_toric_quasi_campana_manin_power_saving_impl ρ h_aniso fan hm_pos hm_gal h_nef
      (weakCampanaMultiplicitySet_quasiCampana fan hm_pos hm_gal) hS_fin hS_bad
  rw [hexp] at hdeg
  exact ⟨P, δ, C, hdeg, hc, hδ, hC, hbound⟩

/-! ## 5. Explicit Non-Vacuity Witness: Blown-Up Log-Fano Toric `3`-Fold over `ℚ(ζ_5)` (`ℬ' ≠ ∅`) -/

section BlownUpP3Witness

private def ZeroSumLat (G : Type*) [Fintype G] : AddSubgroup (G → ℤ) where
  carrier := {f : G → ℤ | ∑ g : G, f g = 0}
  add_mem' {f₁ f₂} h₁ h₂ := by
    change ∑ g : G, (f₁ g + f₂ g) = 0
    rw [Finset.sum_add_distrib, h₁, h₂, add_zero]
  zero_mem' := by simp
  neg_mem' {f} h := by
    change ∑ g : G, -f g = 0
    rw [Finset.sum_neg_distrib, h, neg_zero]

private def zeroSumEquiv {G : Type*} [Group G] [Fintype G] (σ : G) :
    ↥(ZeroSumLat G) ≃ₗ[ℤ] ↥(ZeroSumLat G) where
  toFun f := ⟨fun g => f.1 (σ⁻¹ * g), by
    change ∑ g : G, f.1 ((Equiv.mulLeft σ⁻¹) g) = 0
    exact (Equiv.sum_comp (Equiv.mulLeft σ⁻¹) f.1).trans f.2⟩
  invFun f := ⟨fun g => f.1 (σ * g), by
    change ∑ g : G, f.1 ((Equiv.mulLeft σ) g) = 0
    exact (Equiv.sum_comp (Equiv.mulLeft σ) f.1).trans f.2⟩
  map_add' _ _ := by ext g; rfl
  map_smul' _ _ := by ext g; rfl
  left_inv f := by ext g; simp
  right_inv f := by ext g; simp

private def zeroSumAct (G : Type*) [Group G] [Fintype G] :
    G →* (↥(ZeroSumLat G) ≃ₗ[ℤ] ↥(ZeroSumLat G)) where
  toFun := zeroSumEquiv
  map_one' := by ext f g; simp [zeroSumEquiv]
  map_mul' σ₁ σ₂ := by ext f g; simp [zeroSumEquiv, mul_inv_rev, mul_assoc]

private lemma zeroSumAct_anisotropic {K E : Type*} [Field K] [Field E] [Algebra K E]
    [Fintype Gal(E/K)] (hcard : Fintype.card Gal(E/K) = 4) :
    IsAnisotropicTorus (zeroSumAct Gal(E/K)) := by
  intro f hf
  have hconst : ∀ g : Gal(E/K), f.1 g = f.1 1 := by
    intro g
    have hg := congrArg (fun x : ↥(ZeroSumLat Gal(E/K)) => x.1 g) (hf g)
    simpa [zeroSumAct, zeroSumEquiv] using hg.symm
  have hsum : ∑ g : Gal(E/K), f.1 g = 0 := f.2
  have hsum' : (Fintype.card Gal(E/K) : ℤ) * f.1 1 = 0 := by
    have : ∑ g : Gal(E/K), f.1 g = ∑ _g : Gal(E/K), f.1 1 :=
      sum_congr rfl fun g _ => hconst g
    rw [this, sum_const, card_univ, nsmul_eq_mul] at hsum
    exact hsum
  rw [hcard] at hsum'
  have hf1 : f.1 1 = 0 := by omega
  ext g
  change f.1 g = 0
  rw [hconst g, hf1]

private def eDiff {G : Type*} [Fintype G] [DecidableEq G] (a b : G) : ↥(ZeroSumLat G) :=
  ⟨fun x => (if x = a then 1 else 0) - (if x = b then 1 else 0), by
    change ∑ x : G, ((if x = a then (1 : ℤ) else 0) - (if x = b then 1 else 0)) = 0
    simp [Finset.sum_sub_distrib]⟩

private lemma eDiff_sub_base {G : Type*} [Group G] [Fintype G] [DecidableEq G] (a b : G) :
    eDiff a b = eDiff a 1 - eDiff b 1 := by
  ext x
  change (if x = a then (1 : ℤ) else 0) - (if x = b then 1 else 0) =
    ((if x = a then 1 else 0) - (if x = 1 then 1 else 0)) -
      ((if x = b then 1 else 0) - (if x = 1 then 1 else 0))
  ring

private def complPair {G : Type*} [Fintype G] [DecidableEq G] (h k : G) : Finset G :=
  (univ.erase h).erase k

private lemma mem_complPair {G : Type*} [Fintype G] [DecidableEq G] {h k g : G} :
    g ∈ complPair h k ↔ g ≠ k ∧ g ≠ h := by
  simp [complPair]

private lemma card_complPair {G : Type*} [Fintype G] [DecidableEq G]
    (hcard : Fintype.card G = 4) {h k : G} (hne : h ≠ k) :
    (complPair h k).card = 2 := by
  unfold complPair
  have hk : k ∈ univ.erase h := mem_erase.mpr ⟨Ne.symm hne, mem_univ k⟩
  rw [card_erase_of_mem hk, card_erase_of_mem (mem_univ h), card_univ, hcard]

private def blowUpCone {G : Type*} [Fintype G] [DecidableEq G] (h k : G) : Finset (G ⊕ G) :=
  insert (Sum.inr h) ((complPair h k).map ⟨Sum.inl, Sum.inl_injective⟩)

private lemma inr_mem_blowUpCone {G : Type*} [Fintype G] [DecidableEq G] {h k a : G} :
    Sum.inr a ∈ blowUpCone h k ↔ a = h := by
  simp [blowUpCone]

private lemma inl_mem_blowUpCone {G : Type*} [Fintype G] [DecidableEq G] {h k g : G} :
    Sum.inl g ∈ blowUpCone h k ↔ g ≠ k ∧ g ≠ h := by
  simp [blowUpCone, complPair]

private lemma blowUpCone_inj {G : Type*} [Fintype G] [DecidableEq G]
    {h₁ k₁ h₂ k₂ : G} (hne₁ : h₁ ≠ k₁) (heq : blowUpCone h₁ k₁ = blowUpCone h₂ k₂) :
    h₁ = h₂ ∧ k₁ = k₂ := by
  have hh : h₁ = h₂ := by
    have : Sum.inr h₁ ∈ blowUpCone h₂ k₂ := by
      rw [← heq]
      exact inr_mem_blowUpCone.mpr rfl
    exact inr_mem_blowUpCone.mp this
  subst hh
  refine ⟨rfl, ?_⟩
  by_contra hk
  have : Sum.inl k₁ ∈ blowUpCone h₁ k₂ := inl_mem_blowUpCone.mpr ⟨hk, Ne.symm hne₁⟩
  rw [← heq, inl_mem_blowUpCone] at this
  exact this.1 rfl

private def blowUpRayPerm {G : Type*} [Group G] (σ : G) : Equiv.Perm (G ⊕ G) :=
  Equiv.sumCongr (Equiv.mulLeft σ) (Equiv.mulLeft σ)

private def blowUpRayAct (G : Type*) [Group G] : G →* Equiv.Perm (G ⊕ G) where
  toFun := blowUpRayPerm
  map_one' := by
    ext x
    cases x <;> simp [blowUpRayPerm]
  map_mul' σ₁ σ₂ := by
    ext x
    cases x <;> simp [blowUpRayPerm, mul_assoc]

private def blowUpRayGen {G : Type*} [Fintype G] (i : G ⊕ G) : ↥(ZeroSumLat G) →+ ℤ :=
  match i with
  | Sum.inl g =>
    { toFun := fun f => f.1 g
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  | Sum.inr h =>
    { toFun := fun f => -f.1 h
      map_zero' := by simp
      map_add' := fun _ _ => by simp; ring }

private def blowUpMaxCones (G : Type*) [Fintype G] [DecidableEq G] :
    Finset (Finset (G ⊕ G)) :=
  (univ.filter (fun p : G × G => p.1 ≠ p.2)).image (fun p => blowUpCone p.1 p.2)

private def blowUpDual {G : Type*} [Fintype G] [DecidableEq G]
    (h k : G) (i : G ⊕ G) : ↥(ZeroSumLat G) :=
  match i with
  | Sum.inr _ => eDiff k h
  | Sum.inl g => eDiff g k

private lemma mem_blowUpMaxCones_iff {G : Type*} [Fintype G] [DecidableEq G]
    {τ : Finset (G ⊕ G)} :
    τ ∈ blowUpMaxCones G ↔ ∃ p : G × G, p.1 ≠ p.2 ∧ blowUpCone p.1 p.2 = τ := by
  simp [blowUpMaxCones]

private def blowUpDualOfMem {G : Type*} [Fintype G] [DecidableEq G]
    (τ : Finset (G ⊕ G)) (hτ : τ ∈ blowUpMaxCones G) : G ⊕ G → ↥(ZeroSumLat G) :=
  let p := (mem_blowUpMaxCones_iff.mp hτ).choose
  blowUpDual p.1 p.2

private lemma blowUpDualOfMem_eq {G : Type*} [Fintype G] [DecidableEq G]
    {h k : G} (_hne : h ≠ k) (hτ : blowUpCone h k ∈ blowUpMaxCones G) :
    blowUpDualOfMem (blowUpCone h k) hτ = blowUpDual h k := by
  have hspec := (mem_blowUpMaxCones_iff.mp hτ).choose_spec
  have heq := blowUpCone_inj hspec.1 hspec.2
  change blowUpDual (mem_blowUpMaxCones_iff.mp hτ).choose.1
    (mem_blowUpMaxCones_iff.mp hτ).choose.2 = blowUpDual h k
  rw [heq.1, heq.2]

private lemma exists_other_elem {G : Type*} [Fintype G] [DecidableEq G]
    (hcard : Fintype.card G = 4) (a : G) : ∃ b : G, b ≠ a := by
  have hpos : 0 < (univ.erase a).card := by
    rw [card_erase_of_mem (mem_univ a), card_univ, hcard]
    omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
  exact ⟨b, (mem_erase.mp hb).1⟩

private lemma exists_third_elem {G : Type*} [Fintype G] [DecidableEq G]
    (hcard : Fintype.card G = 4) {a b : G} (hne : a ≠ b) : ∃ c : G, c ≠ b ∧ c ≠ a := by
  have hpos : 0 < (complPair a b).card := by
    rw [card_complPair hcard hne]
    omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
  exact ⟨c, mem_complPair.mp hc⟩

private lemma pot_eDiff {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (x : ↥(ZeroSumLat G) →+ ℝ) (a b : G) :
    x (eDiff a b) = x (eDiff a 1) - x (eDiff b 1) := by
  rw [eDiff_sub_base, map_sub]

private lemma cone_bounds_of_nonneg {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {x : ↥(ZeroSumLat G) →+ ℝ} {h k : G} (hne : h ≠ k)
    (hx : ∀ i ∈ blowUpCone h k, 0 ≤ x (blowUpDual h k i)) :
    x (eDiff h 1) ≤ x (eDiff k 1) ∧
      (∀ g : G, g ≠ h → x (eDiff k 1) ≤ x (eDiff g 1)) ∧
      (∀ g : G, x (eDiff h 1) ≤ x (eDiff g 1)) := by
  have hhk : x (eDiff h 1) ≤ x (eDiff k 1) := by
    have h0 := hx (Sum.inr h) (inr_mem_blowUpCone.mpr rfl)
    dsimp only [blowUpDual] at h0
    rw [pot_eDiff] at h0
    linarith
  have hkg : ∀ g : G, g ≠ h → x (eDiff k 1) ≤ x (eDiff g 1) := by
    intro g hgh
    by_cases hgk : g = k
    · subst hgk; exact le_rfl
    · have h0 := hx (Sum.inl g) (inl_mem_blowUpCone.mpr ⟨hgk, hgh⟩)
      dsimp only [blowUpDual] at h0
      rw [pot_eDiff] at h0
      linarith
  refine ⟨hhk, hkg, fun g => ?_⟩
  by_cases hgh : g = h
  · subst hgh; exact le_rfl
  · exact hhk.trans (hkg g hgh)

private def blownUpP3Fan {K E : Type*} [Field K] [Field E] [Algebra K E]
    [Fintype Gal(E/K)] [DecidableEq Gal(E/K)]
    (hcard : Fintype.card Gal(E/K) = 4) :
    SmoothCompleteToricFan ↥(ZeroSumLat Gal(E/K)) (zeroSumAct Gal(E/K))
      (Gal(E/K) ⊕ Gal(E/K)) where
  rayAct := blowUpRayAct Gal(E/K)
  rayGen := blowUpRayGen
  maxCones := blowUpMaxCones Gal(E/K)
  dualChar := blowUpDualOfMem
  nonempty_maxCones := by
    obtain ⟨k, hk⟩ := exists_other_elem hcard (1 : Gal(E/K))
    refine ⟨blowUpCone 1 k, mem_blowUpMaxCones_iff.mpr ⟨(1, k), hk.symm, rfl⟩⟩
  ray_in_maxCone i := by
    cases i with
    | inr h =>
      obtain ⟨k, hk⟩ := exists_other_elem hcard h
      exact ⟨blowUpCone h k, mem_blowUpMaxCones_iff.mpr ⟨(h, k), hk.symm, rfl⟩,
        inr_mem_blowUpCone.mpr rfl⟩
    | inl g =>
      obtain ⟨h, hhg⟩ := exists_other_elem hcard g
      obtain ⟨k, hkh, hkg⟩ := exists_third_elem hcard (Ne.symm hhg)
      exact ⟨blowUpCone h k, mem_blowUpMaxCones_iff.mpr ⟨(h, k), hkh.symm, rfl⟩,
        inl_mem_blowUpCone.mpr ⟨hkg.symm, hhg.symm⟩⟩
  rayGen_equivariant σ i f := by
    cases i with
    | inl g =>
      change (zeroSumAct Gal(E/K) σ f).1 (σ * g) = f.1 g
      simp [zeroSumAct, zeroSumEquiv]
    | inr h =>
      change -(zeroSumAct Gal(E/K) σ f).1 (σ * h) = -f.1 h
      simp [zeroSumAct, zeroSumEquiv]
  maxCones_equivariant σ {τ} hτ := by
    rcases mem_blowUpMaxCones_iff.mp hτ with ⟨⟨h, k⟩, hne, rfl⟩
    rw [mem_blowUpMaxCones_iff]
    refine ⟨(σ * h, σ * k), fun heq => hne (mul_left_cancel heq), ?_⟩
    ext x
    cases x with
    | inr a =>
      rw [inr_mem_blowUpCone, Finset.mem_map]
      constructor
      · rintro rfl
        exact ⟨Sum.inr h, inr_mem_blowUpCone.mpr rfl, rfl⟩
      · rintro ⟨y, hy, heq⟩
        cases y with
        | inl g => cases heq
        | inr b =>
          rw [inr_mem_blowUpCone.mp hy] at heq
          exact Sum.inr.inj heq.symm
    | inl a =>
      rw [inl_mem_blowUpCone, Finset.mem_map]
      constructor
      · rintro ⟨hak, hah⟩
        refine ⟨Sum.inl (σ⁻¹ * a), inl_mem_blowUpCone.mpr ⟨?_, ?_⟩, ?_⟩
        · intro h1
          apply hak
          calc a = σ * (σ⁻¹ * a) := by simp
            _ = σ * k := by rw [h1]
        · intro h1
          apply hah
          calc a = σ * (σ⁻¹ * a) := by simp
            _ = σ * h := by rw [h1]
        · change Sum.inl (σ * (σ⁻¹ * a)) = Sum.inl a
          simp
      · rintro ⟨y, hy, heq⟩
        cases y with
        | inr b => cases heq
        | inl g =>
          rcases inl_mem_blowUpCone.mp hy with ⟨hgk, hgh⟩
          have ha : a = σ * g := Sum.inl.inj heq.symm
          subst ha
          exact ⟨fun h1 => hgk (mul_left_cancel h1), fun h1 => hgh (mul_left_cancel h1)⟩
  smooth_dual_pairing {τ} hτ {i j} hi hj := by
    rcases mem_blowUpMaxCones_iff.mp hτ with ⟨⟨h, k⟩, hne, rfl⟩
    change h ≠ k at hne
    rw [blowUpDualOfMem_eq hne hτ]
    cases i with
    | inr a =>
      rcases inr_mem_blowUpCone.mp hi with rfl
      cases j with
      | inr b =>
        rcases inr_mem_blowUpCone.mp hj with rfl
        simp [blowUpRayGen, blowUpDual, eDiff, hne]
      | inl g' =>
        rcases inl_mem_blowUpCone.mp hj with ⟨hg'k, hg'h⟩
        simp [blowUpRayGen, blowUpDual, eDiff, hg'k, hg'h]
    | inl g =>
      rcases inl_mem_blowUpCone.mp hi with ⟨hgk, hgh⟩
      cases j with
      | inr b =>
        rcases inr_mem_blowUpCone.mp hj with rfl
        simp [blowUpRayGen, blowUpDual, eDiff, hgh.symm, hne]
      | inl g' =>
        rcases inl_mem_blowUpCone.mp hj with ⟨hg'k, _⟩
        simp only [blowUpRayGen, blowUpDual, eDiff, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hg'k,
          ↓reduceIte, sub_zero, Sum.inl.injEq]
        by_cases hgg' : g = g'
        · subst hgg'; simp
        · simp [hgg', Ne.symm hgg']
  smooth_span {τ} hτ f := by
    rcases mem_blowUpMaxCones_iff.mp hτ with ⟨⟨h, k⟩, hne, rfl⟩
    change h ≠ k at hne
    rw [blowUpDualOfMem_eq hne hτ]
    have hnot : Sum.inr h ∉ (complPair h k).map ⟨Sum.inl, Sum.inl_injective⟩ := by simp
    unfold blowUpCone
    rw [sum_insert hnot, sum_map]
    have hcoe_sum : ∀ (s : Finset Gal(E/K)) (φ : Gal(E/K) → ↥(ZeroSumLat Gal(E/K))) (x : Gal(E/K)),
        (∑ g ∈ s, φ g).1 x = ∑ g ∈ s, (φ g).1 x := by
      intro s φ x
      induction s using Finset.cons_induction with
      | empty => rfl
      | cons a s ha ih =>
        rw [sum_cons, sum_cons]
        exact congrArg ((φ a).1 x + ·) ih
    have hcoe_zsmul : ∀ (c : ℤ) (v : ↥(ZeroSumLat Gal(E/K))) (x : Gal(E/K)),
        (c • v).1 x = c * v.1 x := fun c v x => by
      change (c • v.1) x = c * v.1 x
      simp
    ext x
    change f.1 x =
      ((-f.1 h) • eDiff k h).1 x +
        (∑ g ∈ complPair h k, (f.1 g) • eDiff g k).1 x
    rw [hcoe_zsmul, hcoe_sum]
    have hsum_z :
        ∑ g ∈ complPair h k, ((f.1 g) • eDiff g k).1 x =
          ∑ g ∈ complPair h k, f.1 g * (eDiff g k).1 x :=
      sum_congr rfl fun g _ => hcoe_zsmul (f.1 g) (eDiff g k) x
    rw [hsum_z]
    by_cases hxh : x = h
    · subst hxh
      have h0 : ∑ g ∈ complPair x k, f.1 g * (eDiff g k).1 x = 0 := by
        refine Finset.sum_eq_zero fun g hg => ?_
        rcases mem_complPair.mp hg with ⟨_, hgx⟩
        simp [eDiff, hgx.symm, hne]
      rw [h0, add_zero]
      simp [eDiff, hne]
    · by_cases hxk : x = k
      · subst hxk
        have hsum_compl :
            ∑ g ∈ complPair h x, f.1 g * (eDiff g x).1 x = -∑ g ∈ complPair h x, f.1 g := by
          rw [← Finset.sum_neg_distrib]
          refine sum_congr rfl fun g hg => ?_
          rcases mem_complPair.mp hg with ⟨hgx, _⟩
          simp [eDiff, hgx.symm]
        rw [hsum_compl]
        have he1 : (eDiff x h).1 x = 1 := by simp [eDiff, Ne.symm hne]
        rw [he1]
        have huniv : ∑ g : Gal(E/K), f.1 g = f.1 h + f.1 x + ∑ g ∈ complPair h x, f.1 g := by
          have hk_mem : x ∈ univ.erase h := mem_erase.mpr ⟨Ne.symm hne, mem_univ x⟩
          rw [← insert_erase (mem_univ h), sum_insert (notMem_erase h univ),
            ← insert_erase hk_mem, sum_insert (notMem_erase x _)]
          unfold complPair
          ring
        have hf0 : ∑ g : Gal(E/K), f.1 g = 0 := f.2
        linarith
      · have hx_mem : x ∈ complPair h k := mem_complPair.mpr ⟨hxk, hxh⟩
        have he0 : (eDiff k h).1 x = 0 := by simp [eDiff, hxk, hxh]
        rw [he0, mul_zero, zero_add]
        have hsum_compl :
            ∑ g ∈ complPair h k, f.1 g * (eDiff g k).1 x =
              ∑ g ∈ complPair h k, if g = x then f.1 g else 0 := by
          refine sum_congr rfl fun g _ => ?_
          by_cases hgx : g = x
          · subst hgx; simp [eDiff, hxk]
          · simp [eDiff, hxk, Ne.symm hgx, hgx]
        rw [hsum_compl]
        simp [hx_mem]
  fan_complete x := by
    let pot : Gal(E/K) → ℝ := fun a => x (eDiff a 1)
    obtain ⟨h, _, hh_min⟩ := exists_min_image univ pot univ_nonempty
    have herase_ne : (univ.erase h).Nonempty := by
      obtain ⟨b, hb⟩ := exists_other_elem hcard h
      exact ⟨b, mem_erase.mpr ⟨hb, mem_univ b⟩⟩
    obtain ⟨k, hk_mem, hk_min⟩ := exists_min_image (univ.erase h) pot herase_ne
    have hne : h ≠ k := (mem_erase.mp hk_mem).1.symm
    have hτ : blowUpCone h k ∈ blowUpMaxCones Gal(E/K) :=
      mem_blowUpMaxCones_iff.mpr ⟨(h, k), hne, rfl⟩
    refine ⟨blowUpCone h k, hτ, fun i hi => ?_⟩
    rw [blowUpDualOfMem_eq hne hτ]
    cases i with
    | inr a =>
      rw [inr_mem_blowUpCone.mp hi]
      dsimp only [blowUpDual]
      rw [pot_eDiff]
      exact sub_nonneg.mpr (hh_min k (mem_univ k))
    | inl g =>
      rcases inl_mem_blowUpCone.mp hi with ⟨_, hgh⟩
      dsimp only [blowUpDual]
      rw [pot_eDiff]
      exact sub_nonneg.mpr (hk_min g (mem_erase.mpr ⟨hgh, mem_univ g⟩))
  fan_cone_inter x {τ₁ τ₂} hτ₁ hτ₂ hx₁ hx₂ i hi₁ hpos := by
    rcases mem_blowUpMaxCones_iff.mp hτ₁ with ⟨⟨h₁, k₁⟩, hne₁, rfl⟩
    rcases mem_blowUpMaxCones_iff.mp hτ₂ with ⟨⟨h₂, k₂⟩, hne₂, rfl⟩
    change h₁ ≠ k₁ at hne₁
    change h₂ ≠ k₂ at hne₂
    rw [blowUpDualOfMem_eq hne₁ hτ₁] at hx₁ hpos ⊢
    rw [blowUpDualOfMem_eq hne₂ hτ₂] at hx₂ ⊢
    have hb₁ := cone_bounds_of_nonneg hne₁ hx₁
    have hb₂ := cone_bounds_of_nonneg hne₂ hx₂
    have hh_eq : x (eDiff h₁ 1) = x (eDiff h₂ 1) :=
      le_antisymm (hb₁.2.2 h₂) (hb₂.2.2 h₁)
    have hk_eq : x (eDiff k₁ 1) = x (eDiff k₂ 1) := by
      by_cases hh : h₁ = h₂
      · subst hh
        exact le_antisymm (hb₁.2.1 k₂ hne₂.symm) (hb₂.2.1 k₁ hne₁.symm)
      · have hk₁ : x (eDiff k₁ 1) = x (eDiff h₁ 1) :=
          le_antisymm ((hb₁.2.1 h₂ (Ne.symm hh)).trans_eq hh_eq.symm) hb₁.1
        have hk₂ : x (eDiff k₂ 1) = x (eDiff h₂ 1) :=
          le_antisymm ((hb₂.2.1 h₁ hh).trans_eq hh_eq) hb₂.1
        linarith
    cases i with
    | inr a =>
      rcases inr_mem_blowUpCone.mp hi₁ with rfl
      dsimp only [blowUpDual] at hpos ⊢
      rw [pot_eDiff] at hpos
      rw [pot_eDiff x k₁ a, pot_eDiff x k₂ h₂]
      have hh : a = h₂ := by
        by_contra hne_h
        have := hb₁.2.1 h₂ (Ne.symm hne_h)
        linarith
      exact ⟨inr_mem_blowUpCone.mpr hh, by linarith⟩
    | inl g =>
      rcases inl_mem_blowUpCone.mp hi₁ with ⟨hgk₁, hgh₁⟩
      dsimp only [blowUpDual] at hpos ⊢
      rw [pot_eDiff] at hpos
      rw [pot_eDiff x g k₁, pot_eDiff x g k₂]
      have hgk₂ : g ≠ k₂ := by
        intro heq; subst heq; linarith
      have hgh₂ : g ≠ h₂ := by
        intro heq; subst heq; linarith [hb₂.1]
      exact ⟨inl_mem_blowUpCone.mpr ⟨hgk₂, hgh₂⟩, by linarith⟩

private def blownUpP3Weights {G : Type*} : G ⊕ G → ℕ
  | Sum.inl _ => 4
  | Sum.inr _ => 2

private lemma blownUpP3_cone_eval {K E : Type*} [Field K] [Field E] [Algebra K E]
    [Fintype Gal(E/K)] [DecidableEq Gal(E/K)]
    (hcard : Fintype.card Gal(E/K) = 4)
    (x : ↥(ZeroSumLat Gal(E/K)) →+ ℝ) {h k : Gal(E/K)} (hne : h ≠ k)
    (hτ : blowUpCone h k ∈ (blownUpP3Fan hcard).maxCones)
    (hx : ∀ i ∈ blowUpCone h k, 0 ≤ x ((blownUpP3Fan hcard).dualChar (blowUpCone h k) hτ i)) :
    fanLogAnticanonical (blownUpP3Fan hcard) blownUpP3Weights x =
      (1 / 4 : ℝ) * ∑ g ∈ complPair h k, (x (eDiff g 1) - x (eDiff h 1)) := by
  rw [fanLogAnticanonical_eq_of_mem_cone (blownUpP3Fan hcard) blownUpP3Weights x hτ hx]
  have hd : (blownUpP3Fan hcard).dualChar (blowUpCone h k) hτ = blowUpDual h k :=
    blowUpDualOfMem_eq hne hτ
  rw [hd]
  have hnot : Sum.inr h ∉ (complPair h k).map ⟨Sum.inl, Sum.inl_injective⟩ := by simp
  unfold blowUpCone
  rw [sum_insert hnot, sum_map]
  simp only [Function.Embedding.coeFn_mk, blownUpP3Weights, blowUpDual, Nat.cast_ofNat]
  rw [pot_eDiff]
  have hsum_pot :
      ∑ x_1 ∈ complPair h k, (1 / (4 : ℝ)) * x (eDiff x_1 k) =
        (1 / (4 : ℝ)) * ∑ x_1 ∈ complPair h k, (x (eDiff x_1 1) - x (eDiff k 1)) := by
    rw [mul_sum]
    exact sum_congr rfl fun g _ => by rw [pot_eDiff]
  rw [hsum_pot, Finset.sum_sub_distrib, sum_const, card_complPair hcard hne, nsmul_eq_mul,
    Finset.sum_sub_distrib, sum_const, card_complPair hcard hne, nsmul_eq_mul]
  push_cast
  ring

private lemma blownUpP3_cone_max_bound {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hcard : Fintype.card G = 4)
    (x : ↥(ZeroSumLat G) →+ ℝ) {h k h' k' : G} (hne : h ≠ k) (hne' : h' ≠ k')
    (hx : ∀ i ∈ blowUpCone h k, 0 ≤ x (blowUpDual h k i)) :
    (1 / 4 : ℝ) * ∑ g ∈ complPair h' k', (x (eDiff g 1) - x (eDiff h' 1)) ≤
      (1 / 4 : ℝ) * ∑ g ∈ complPair h k, (x (eDiff g 1) - x (eDiff h 1)) := by
  have hb := cone_bounds_of_nonneg hne hx
  let f : G → ℝ := fun g => x (eDiff g 1) - x (eDiff k 1)
  have hf_nonneg : ∀ g ∈ complPair h k, 0 ≤ f g := fun g hg =>
    sub_nonneg.mpr (hb.2.1 g (mem_complPair.mp hg).2)
  have hf_nonpos : ∀ g ∉ complPair h k, f g ≤ 0 := by
    intro g hg
    by_cases hgh : g = h
    · subst hgh; exact sub_nonpos.mpr hb.1
    · by_cases hgk : g = k
      · subst hgk; simp [f]
      · exact absurd (mem_complPair.mpr ⟨hgk, hgh⟩) hg
  have hsum_f : ∑ g ∈ complPair h' k', f g ≤ ∑ g ∈ complPair h k, f g := by
    rw [← Finset.sdiff_union_inter (complPair h' k') (complPair h k),
      sum_union (Finset.disjoint_sdiff_inter (complPair h' k') (complPair h k))]
    have hsdiff_le : ∑ g ∈ complPair h' k' \ complPair h k, f g ≤ 0 :=
      Finset.sum_nonpos fun g hg => hf_nonpos g (mem_sdiff.mp hg).2
    have hinter_le : ∑ g ∈ complPair h' k' ∩ complPair h k, f g ≤ ∑ g ∈ complPair h k, f g :=
      Finset.sum_le_sum_of_subset_of_nonneg inter_subset_right fun g hg _ => hf_nonneg g hg
    linarith
  have hpot_le : ∑ g ∈ complPair h' k', x (eDiff g 1) ≤ ∑ g ∈ complPair h k, x (eDiff g 1) := by
    simp only [f, Finset.sum_sub_distrib, sum_const, card_complPair hcard hne,
      card_complPair hcard hne', nsmul_eq_mul, Nat.cast_ofNat] at hsum_f
    linarith
  have hh_le : x (eDiff h 1) ≤ x (eDiff h' 1) := hb.2.2 h'
  have hdiff_le :
      ∑ g ∈ complPair h' k', (x (eDiff g 1) - x (eDiff h' 1)) ≤
        ∑ g ∈ complPair h k, (x (eDiff g 1) - x (eDiff h 1)) := by
    simp only [Finset.sum_sub_distrib, sum_const, card_complPair hcard hne,
      card_complPair hcard hne', nsmul_eq_mul, Nat.cast_ofNat]
    linarith
  linarith

private lemma blownUpP3_isLogAnticanonicalNef {K E : Type*} [Field K] [Field E] [Algebra K E]
    [Fintype Gal(E/K)] [DecidableEq Gal(E/K)]
    (hcard : Fintype.card Gal(E/K) = 4) :
    IsLogAnticanonicalNef (blownUpP3Fan hcard) blownUpP3Weights := by
  intro x y
  let fan := blownUpP3Fan hcard
  obtain ⟨τxy, hτxy, hxy⟩ := fan.fan_complete (x + y)
  obtain ⟨τx, hτx, hx⟩ := fan.fan_complete x
  obtain ⟨τy, hτy, hy⟩ := fan.fan_complete y
  rcases mem_blowUpMaxCones_iff.mp hτxy with ⟨⟨h, k⟩, hne, rfl⟩
  rcases mem_blowUpMaxCones_iff.mp hτx with ⟨⟨hx₁, kx₁⟩, hnex, rfl⟩
  rcases mem_blowUpMaxCones_iff.mp hτy with ⟨⟨hy₁, ky₁⟩, hney, rfl⟩
  dsimp at hne hnex hney
  have hx' : ∀ i ∈ blowUpCone hx₁ kx₁, 0 ≤ x (blowUpDual hx₁ kx₁ i) := by
    simpa [show fan.dualChar (blowUpCone hx₁ kx₁) hτx = blowUpDual hx₁ kx₁ from
      blowUpDualOfMem_eq hnex hτx] using hx
  have hy' : ∀ i ∈ blowUpCone hy₁ ky₁, 0 ≤ y (blowUpDual hy₁ ky₁ i) := by
    simpa [show fan.dualChar (blowUpCone hy₁ ky₁) hτy = blowUpDual hy₁ ky₁ from
      blowUpDualOfMem_eq hney hτy] using hy
  rw [blownUpP3_cone_eval hcard (x + y) hne hτxy hxy,
    blownUpP3_cone_eval hcard x hnex hτx hx,
    blownUpP3_cone_eval hcard y hney hτy hy]
  have hsplit :
      (1 / 4 : ℝ) * ∑ g ∈ complPair h k, ((x + y) (eDiff g 1) - (x + y) (eDiff h 1)) =
        ((1 / 4 : ℝ) * ∑ g ∈ complPair h k, (x (eDiff g 1) - x (eDiff h 1))) +
          ((1 / 4 : ℝ) * ∑ g ∈ complPair h k, (y (eDiff g 1) - y (eDiff h 1))) := by
    simp only [AddMonoidHom.add_apply]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine sum_congr rfl fun g _ => by ring
  rw [hsplit]
  exact add_le_add (blownUpP3_cone_max_bound hcard x hnex hne hx')
    (blownUpP3_cone_max_bound hcard y hney hne hy')

private lemma blownUpP3_picardRank {K E : Type*} [Field K] [Field E] [Algebra K E]
    [Fintype Gal(E/K)] [DecidableEq Gal(E/K)]
    (hcard : Fintype.card Gal(E/K) = 4) :
    toricPicardRank (blownUpP3Fan hcard) = 2 := by
  rw [toricPicardRank_eq_rayOrbitCount (zeroSumAct_anisotropic hcard) (blownUpP3Fan hcard)]
  unfold rayOrbitCount
  let fan := blownUpP3Fan hcard
  let _ : MulAction Gal(E/K) (Gal(E/K) ⊕ Gal(E/K)) := fanRayMulAction fan
  let Q := Quotient (MulAction.orbitRel Gal(E/K) (Gal(E/K) ⊕ Gal(E/K)))
  let f : Bool → Q := fun b =>
    if b then Quotient.mk _ (Sum.inr 1) else Quotient.mk _ (Sum.inl 1)
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro b₁ b₂ heq
      cases b₁ <;> cases b₂
      · rfl
      · exfalso
        have hrel := Quotient.exact heq
        rcases MulAction.mem_orbit_iff.mp hrel with ⟨σ, hσ⟩
        cases hσ
      · exfalso
        have hrel := Quotient.exact heq
        rcases MulAction.mem_orbit_iff.mp hrel with ⟨σ, hσ⟩
        cases hσ
      · rfl
    · intro q
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      cases x with
      | inl g =>
        refine ⟨false, Quotient.sound ?_⟩
        exact ⟨g⁻¹, by change Sum.inl (g⁻¹ * g) = Sum.inl 1; simp⟩
      | inr h =>
        refine ⟨true, Quotient.sound ?_⟩
        exact ⟨h⁻¹, by change Sum.inr (h⁻¹ * h) = Sum.inr 1; simp⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij)]
  simp

private lemma blownUpP3_singleOrbitCritical_pos {K E : Type*} [Field K] [Field E] [Algebra K E]
    [Fintype Gal(E/K)] [DecidableEq Gal(E/K)]
    (hcard : Fintype.card Gal(E/K) = 4) :
    0 < singleOrbitCriticalOrbitCount (blownUpP3Fan hcard) blownUpP3Weights := by
  let fan := blownUpP3Fan hcard
  obtain ⟨k, hk1⟩ := exists_other_elem hcard (1 : Gal(E/K))
  have hne : (1 : Gal(E/K)) ≠ k := hk1.symm
  let n₀ : Gal(E/K) ⊕ Gal(E/K) → ℕ := fun i =>
    match i with
    | Sum.inl g => if g ∈ complPair 1 k then 2 else 0
    | Sum.inr _ => 0
  have hn₀ : IsSingleOrbitCriticalVec fan blownUpP3Weights n₀ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨blowUpCone 1 k, mem_blowUpMaxCones_iff.mpr ⟨(1, k), hne, rfl⟩, fun i hi => ?_⟩
      cases i with
      | inr a => simp [n₀] at hi
      | inl g =>
        have hg : g ∈ complPair 1 k := by
          by_contra hnot
          simp [n₀, hnot] at hi
        exact inl_mem_blowUpCone.mpr (mem_complPair.mp hg)
    · rw [Fintype.sum_sum_type]
      have hinr : ∑ x : Gal(E/K), (n₀ (Sum.inr x) : ℚ) / (blownUpP3Weights (Sum.inr x) : ℚ) = 0 := by
        simp [n₀]
      rw [hinr, add_zero]
      have hinl' :
          ∑ g : Gal(E/K), (n₀ (Sum.inl g) : ℚ) / (blownUpP3Weights (Sum.inl g) : ℚ) =
            ∑ g : Gal(E/K), if g ∈ complPair 1 k then ((2 : ℚ) / 4) else 0 := by
        refine sum_congr rfl fun g _ => ?_
        by_cases hg : g ∈ complPair 1 k <;> simp [n₀, blownUpP3Weights, hg]
      rw [hinl', Finset.sum_ite_mem, univ_inter, sum_const, card_complPair hcard hne, nsmul_eq_mul]
      norm_num
    · intro i heq
      cases i with
      | inl g =>
        have h1 := congrFun heq (Sum.inl g)
        simp only [singleRayVec, ↓reduceIte, blownUpP3Weights] at h1
        by_cases hg : g ∈ complPair 1 k <;> simp [n₀, hg] at h1
      | inr a =>
        have h1 := congrFun heq (Sum.inr a)
        simp [singleRayVec, blownUpP3Weights, n₀] at h1
    · refine ⟨Sum.inl 1, fun j hj => ?_⟩
      cases j with
      | inr a => simp [n₀] at hj
      | inl g =>
        exact ⟨g, by change Sum.inl (g * 1) = Sum.inl g; simp⟩
  have hfin_set : {n : Gal(E/K) ⊕ Gal(E/K) → ℕ | IsSingleOrbitCriticalVec fan blownUpP3Weights n}.Finite := by
    refine ((Set.Finite.pi (fun _ : Gal(E/K) ⊕ Gal(E/K) => Set.finite_Iic 4)).subset ?_)
    intro n hn i _
    have hsum1 : ∑ j : Gal(E/K) ⊕ Gal(E/K), (n j : ℚ) / (blownUpP3Weights j : ℚ) = 1 := hn.2.1
    have hle1 : (n i : ℚ) / (blownUpP3Weights i : ℚ) ≤ 1 := by
      rw [← hsum1]
      exact Finset.single_le_sum
        (f := fun j => (n j : ℚ) / (blownUpP3Weights j : ℚ))
        (fun _ _ => by positivity) (mem_univ i)
    have hmw : blownUpP3Weights i ≤ 4 := by cases i <;> simp [blownUpP3Weights]
    have hmw_pos : (0 : ℚ) < (blownUpP3Weights i : ℚ) := by
      cases i <;> simp [blownUpP3Weights]
    have hni_le : (n i : ℚ) ≤ (blownUpP3Weights i : ℚ) := (div_le_one hmw_pos).mp hle1
    have hni_nat : n i ≤ blownUpP3Weights i := by exact_mod_cast hni_le
    exact hni_nat.trans hmw
  unfold singleOrbitCriticalOrbitCount
  let _ : MulAction Gal(E/K) (Gal(E/K) ⊕ Gal(E/K) → ℕ) := rayVecMulAction fan
  let img := Quotient.mk (MulAction.orbitRel Gal(E/K) (Gal(E/K) ⊕ Gal(E/K) → ℕ)) ''
    {n : Gal(E/K) ⊕ Gal(E/K) → ℕ | IsSingleOrbitCriticalVec fan blownUpP3Weights n}
  have _ : Nonempty img := ⟨⟨_, ⟨n₀, hn₀, rfl⟩⟩⟩
  have _ : Finite img := (hfin_set.image _).to_subtype
  exact Nat.card_pos

/-- **Explicit Non-Vacuity Witness: Blown-Up Picard-Rank-`2` Log-Fano Toric `3`-Fold over `ℚ(ζ_5)`
with Geometrically Singular `ℚ`-Boundary (`ℬ' ≠ ∅`)**:

Over `K = ℚ` with quartic cyclic splitting field `E = ℚ(ζ_5)` (`CyclotomicField 5 ℚ`,
`|Gal(E/ℚ)| = 4`), there exist an explicit `ℚ`-anisotropic `3`-dimensional torus `T`, its `8`-ray,
`12`-cone smooth complete equivariant fan `fan` defining `X_Σ = Bl_{P_0, P_1, P_2, P_3} ℙ^3_ℚ` of
Picard rank `toricPicardRank fan = 2`, and `Gal(E/ℚ)`-invariant positive orbifold weights
`m = (4, 2)` such that:
1. `IsLogAnticanonicalNef fan m` holds (in fact `-K_{X_Σ} - D_{Σ, (4, 2)} = H - (1/4) E` is strictly
   ample, making `(X_Σ, D_{Σ, (4, 2)})` a klt log-Fano pair), and
2. `0 < singleOrbitCriticalOrbitCount fan m` (`ℬ' ≠ ∅`), so `moermanLogExponent` jumps strictly
   above `toricPicardRank fan = 2` with the strict three-way hierarchy
   `2 < moermanLogExponent (Campana) = moermanLogExponent (Darmon) < moermanLogExponent (weakCampana)`—
   demonstrating non-vacuity in the higher-Picard-rank, geometrically singular `K`-boundary regime
   excluded by both `TruthMines.Results.NormFormCampanaManin` (`rank Pic = 1`) and Shute–Streeter Corollary
   2.15 (`ℬ' = ∅`). -/
theorem blownUpP3_cyclotomic5_logFano_jump_witness_impl :
    letI : IsCyclotomicExtension ({5} : Set ℕ) ℚ (CyclotomicField 5 ℚ) :=
      CyclotomicField.isCyclotomicExtension 5 ℚ
    letI : IsGalois ℚ (CyclotomicField 5 ℚ) :=
      IsCyclotomicExtension.isGalois ({5} : Set ℕ) ℚ (CyclotomicField 5 ℚ)
    ∃ (M : Type) (_ : AddCommGroup M)
      (ρ : Gal(CyclotomicField 5 ℚ/ℚ) →* (M ≃ₗ[ℤ] M))
      (R : Type) (_ : Fintype R) (_ : DecidableEq R) (_ : Nonempty R)
      (fan : SmoothCompleteToricFan M ρ R)
      (m : R → ℕ),
      IsAnisotropicTorus ρ ∧
      (∀ i : R, 1 ≤ m i) ∧
      (∀ (σ : Gal(CyclotomicField 5 ℚ/ℚ)) (i : R), m (fan.rayAct σ i) = m i) ∧
      IsLogAnticanonicalNef fan m ∧
      toricPicardRank fan = 2 ∧
      0 < singleOrbitCriticalOrbitCount fan m ∧
      2 < moermanLogExponent fan m (campanaMultiplicitySet fan m) ∧
      moermanLogExponent fan m (darmonMultiplicitySet fan m) =
        moermanLogExponent fan m (campanaMultiplicitySet fan m) ∧
      moermanLogExponent fan m (campanaMultiplicitySet fan m) <
        moermanLogExponent fan m (weakCampanaMultiplicitySet m) := by
  let _ : IsCyclotomicExtension ({5} : Set ℕ) ℚ (CyclotomicField 5 ℚ) :=
    CyclotomicField.isCyclotomicExtension 5 ℚ
  let _ : IsGalois ℚ (CyclotomicField 5 ℚ) :=
    IsCyclotomicExtension.isGalois ({5} : Set ℕ) ℚ (CyclotomicField 5 ℚ)
  let E := CyclotomicField 5 ℚ
  have hcard : Fintype.card Gal(E/ℚ) = 4 := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
    have h := IsCyclotomicExtension.finrank (n := 5) E
      (Polynomial.cyclotomic.irreducible_rat (n := 5) (by norm_num))
    have htot : Nat.totient 5 = 4 := Nat.totient_prime Nat.prime_five
    omega
  let fan := blownUpP3Fan (K := ℚ) (E := E) hcard
  let m : Gal(E/ℚ) ⊕ Gal(E/ℚ) → ℕ := blownUpP3Weights
  have hm_pos : ∀ i, 1 ≤ m i := fun i => by cases i <;> simp [m, blownUpP3Weights]
  have hm_gal : ∀ (σ : Gal(E/ℚ)) (i : Gal(E/ℚ) ⊕ Gal(E/ℚ)), m (fan.rayAct σ i) = m i :=
    fun σ i => by cases i <;> rfl
  have hpic : toricPicardRank fan = 2 := blownUpP3_picardRank hcard
  have hcrit : 0 < singleOrbitCriticalOrbitCount fan m := blownUpP3_singleOrbitCritical_pos hcard
  have hset_c : {n | IsCriticalMultiRayVec fan m (campanaMultiplicitySet fan m) n} =
      {n | IsSingleOrbitCriticalVec fan m n} := by
    ext n; exact isCriticalMultiRayVec_campana_iff fan hm_pos hm_gal n
  have hset_d : {n | IsCriticalMultiRayVec fan m (darmonMultiplicitySet fan m) n} =
      {n | IsSingleOrbitCriticalVec fan m n} := by
    ext n; exact isCriticalMultiRayVec_darmon_iff fan hm_pos hm_gal n
  have hset_w : {n | IsCriticalMultiRayVec fan m (weakCampanaMultiplicitySet m) n} =
      {n | IsAllCriticalVec fan m n} := by
    ext n; exact isCriticalMultiRayVec_weakCampana_iff fan hm_pos n
  have hcamp_gt : 2 < moermanLogExponent fan m (campanaMultiplicitySet fan m) := by
    unfold moermanLogExponent criticalMultiRayOrbitCount
    rw [hpic, hset_c]
    exact Nat.lt_add_of_pos_right hcrit
  have hdarm_eq : moermanLogExponent fan m (darmonMultiplicitySet fan m) =
      moermanLogExponent fan m (campanaMultiplicitySet fan m) := by
    unfold moermanLogExponent criticalMultiRayOrbitCount
    rw [hset_d, hset_c]
  have hsingle_lt_all : singleOrbitCriticalOrbitCount fan m < allCriticalOrbitCount fan m := by
    have hfin_all : {n : Gal(E/ℚ) ⊕ Gal(E/ℚ) → ℕ | IsAllCriticalVec fan m n}.Finite := by
      refine ((Set.Finite.pi (fun _ : Gal(E/ℚ) ⊕ Gal(E/ℚ) => Set.finite_Iic 4)).subset ?_)
      intro n hn i _
      have hle1 : (n i : ℚ) / (m i : ℚ) ≤ 1 := by
        rw [← hn.2.1]
        exact Finset.single_le_sum
          (f := fun j => (n j : ℚ) / (m j : ℚ))
          (fun _ _ => by positivity) (mem_univ i)
      have hmw : m i ≤ 4 := by cases i <;> simp [m, blownUpP3Weights]
      have hmw_pos : (0 : ℚ) < (m i : ℚ) := by cases i <;> simp [m, blownUpP3Weights]
      have hni_nat : n i ≤ m i := by exact_mod_cast (div_le_one hmw_pos).mp hle1
      exact hni_nat.trans hmw
    obtain ⟨k, hk1⟩ := exists_other_elem hcard (1 : Gal(E/ℚ))
    have hne : (1 : Gal(E/ℚ)) ≠ k := hk1.symm
    obtain ⟨g₁, hg₁k, hg₁1⟩ := exists_third_elem hcard hne
    let n_mix : Gal(E/ℚ) ⊕ Gal(E/ℚ) → ℕ := fun i =>
      match i with
      | Sum.inl g => if g = g₁ then 2 else 0
      | Sum.inr h => if h = 1 then 1 else 0
    have hn_mix : IsAllCriticalVec fan m n_mix := by
      refine ⟨⟨blowUpCone 1 k, mem_blowUpMaxCones_iff.mpr ⟨(1, k), hne, rfl⟩, fun i hi => ?_⟩,
        ?_, ?_⟩
      · cases i with
        | inl g =>
          have hg : g = g₁ := by by_contra hnot; simp [n_mix, hnot] at hi
          subst hg
          exact inl_mem_blowUpCone.mpr ⟨hg₁k, hg₁1⟩
        | inr h =>
          have hh : h = 1 := by by_contra hnot; simp [n_mix, hnot] at hi
          subst hh
          exact inr_mem_blowUpCone.mpr rfl
      · rw [Fintype.sum_sum_type]
        have hinl' :
            ∑ g : Gal(E/ℚ), (n_mix (Sum.inl g) : ℚ) / (m (Sum.inl g) : ℚ) =
              ∑ g : Gal(E/ℚ), if g = g₁ then ((2 : ℚ) / 4) else 0 := by
          refine sum_congr rfl fun g _ => ?_
          by_cases hg : g = g₁ <;> simp [n_mix, m, blownUpP3Weights, hg]
        have hinr' :
            ∑ h : Gal(E/ℚ), (n_mix (Sum.inr h) : ℚ) / (m (Sum.inr h) : ℚ) =
              ∑ h : Gal(E/ℚ), if h = 1 then ((1 : ℚ) / 2) else 0 := by
          refine sum_congr rfl fun h _ => ?_
          by_cases hh : h = 1 <;> simp [n_mix, m, blownUpP3Weights, hh]
        rw [hinl', hinr']
        simp
        norm_num
      · intro i heq
        cases i with
        | inl g =>
          have h1 := congrFun heq (Sum.inl g)
          simp only [singleRayVec, ↓reduceIte, m, blownUpP3Weights] at h1
          by_cases hg : g = g₁ <;> simp [n_mix, hg] at h1
        | inr a =>
          have h1 := congrFun heq (Sum.inr a)
          simp only [singleRayVec, ↓reduceIte, m, blownUpP3Weights] at h1
          by_cases ha : a = 1 <;> simp [n_mix, ha] at h1
    let _ : MulAction Gal(E/ℚ) (Gal(E/ℚ) ⊕ Gal(E/ℚ) → ℕ) := rayVecMulAction fan
    let qmk := Quotient.mk (MulAction.orbitRel Gal(E/ℚ) (Gal(E/ℚ) ⊕ Gal(E/ℚ) → ℕ))
    let S_single := qmk '' {n : Gal(E/ℚ) ⊕ Gal(E/ℚ) → ℕ | IsSingleOrbitCriticalVec fan m n}
    let S_all := qmk '' {n : Gal(E/ℚ) ⊕ Gal(E/ℚ) → ℕ | IsAllCriticalVec fan m n}
    have hfin_qall : S_all.Finite := hfin_all.image qmk
    have hsub : S_single ⊂ S_all := by
      rw [Set.ssubset_iff_subset_ne]
      refine ⟨Set.image_mono fun n hn => ⟨hn.1, hn.2.1, hn.2.2.1⟩, ?_⟩
      intro heq
      have hmem_all : qmk n_mix ∈ S_all := ⟨n_mix, hn_mix, rfl⟩
      rw [← heq] at hmem_all
      rcases hmem_all with ⟨n', hn', hq⟩
      obtain ⟨σ, hσ⟩ := Quotient.exact hq
      have hl_ne : n' (Sum.inl (σ * g₁)) ≠ 0 := by
        have hval' := congrFun hσ (Sum.inl (σ * g₁))
        change n_mix (Sum.inl (σ⁻¹ * (σ * g₁))) = n' (Sum.inl (σ * g₁)) at hval'
        rw [inv_mul_cancel_left] at hval'
        rw [← hval']
        simp [n_mix]
      have hr_ne : n' (Sum.inr (σ * 1)) ≠ 0 := by
        have hval' := congrFun hσ (Sum.inr (σ * 1))
        change n_mix (Sum.inr (σ⁻¹ * (σ * 1))) = n' (Sum.inr (σ * 1)) at hval'
        rw [inv_mul_cancel_left] at hval'
        rw [← hval']
        simp [n_mix]
      rcases hn'.2.2.2 with ⟨i₀, hi₀⟩
      obtain ⟨τ₁, hτ₁⟩ := hi₀ _ hl_ne
      obtain ⟨τ₂, hτ₂⟩ := hi₀ _ hr_ne
      cases i₀ with
      | inl g₀ =>
        change Sum.inl (τ₂ * g₀) = Sum.inr (σ * 1) at hτ₂
        cases hτ₂
      | inr h₀ =>
        change Sum.inr (τ₁ * h₀) = Sum.inl (σ * g₁) at hτ₁
        cases hτ₁
    unfold singleOrbitCriticalOrbitCount allCriticalOrbitCount
    change Nat.card S_single < Nat.card S_all
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact Set.ncard_lt_ncard hsub hfin_qall
  have hweak_gt : moermanLogExponent fan m (campanaMultiplicitySet fan m) <
      moermanLogExponent fan m (weakCampanaMultiplicitySet m) := by
    unfold moermanLogExponent criticalMultiRayOrbitCount
    rw [hset_c, hset_w]
    exact Nat.add_lt_add_left hsingle_lt_all (toricPicardRank fan)
  exact ⟨↥(ZeroSumLat Gal(E/ℚ)), inferInstance, zeroSumAct Gal(E/ℚ),
    Gal(E/ℚ) ⊕ Gal(E/ℚ), inferInstance, inferInstance, ⟨Sum.inl 1⟩,
    fan, m, zeroSumAct_anisotropic hcard, hm_pos, hm_gal,
    blownUpP3_isLogAnticanonicalNef hcard, hpic, hcrit, hcamp_gt, hdarm_eq, hweak_gt⟩

end BlownUpP3Witness

end TruthMines.Results.AnisotropicToricMPoints
