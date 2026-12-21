module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import TruthMines.VectorGroupMPoints.Defs
public import TruthMines.VectorGroupMPoints.VectorGroupAdeles

import TruthMines.VectorGroupMPoints.UnramifiedVectorEuler
import TruthMines.VectorGroupMPoints.VectorPerronTauberian

/-!
# Main Theorems: Moerman's Conjecture 1.4, §8 Tamagawa Constants, and Weak Campana Asymptotics on Vector Group Compactifications

This module establishes the structural invariants (`finrank_vectorGroupPoint`,
`vectorPicardRank_eq_boundaryOrbitCount`), the main power-saving counting theorem with Moerman's
exact §8 Tamagawa-measure leading constant (`vector_group_quasi_campana_manin_power_saving`) and
leading-term corollary (`vector_group_quasi_campana_manin_asymptotic`), the three specialization
corollaries matching Moerman's Theorem 1.7 for ordinary Campana, ordinary Darmon, and weak Campana
points, and an explicit non-split multi-projective 3-fold satisfiability witness over `ℚ(ζ₃) / ℚ`
(`nonsplit_multiprojective_vector_jump_witness`) exhibiting strict three-way exponent separation
`2 = rank Pic(X) < b_Campana = b_Darmon = 3 < b_weak = 4`.
-/

open Filter Finset Polynomial Topology
open scoped Classical BigOperators NumberField
open TruthMines.Core.NumberTheory.Arith
open TruthMines.NormFormCampanaManin

@[expose] public noncomputable section

namespace TruthMines.VectorGroupMPoints

/-! ## 1. Weil Restriction Decomposition of `G(F)` and Picard Rank `rank Pic(X) = #(R / Γ)` -/

private lemma rayOrbMk_rayAct {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    (σ : Gal(E/F)) (i : R) :
    rayOrbMk V (V.rayAct σ i) = rayOrbMk V i := by
  let _ : MulAction Gal(E/F) R := vectorRayMulAction V
  exact Quotient.sound ⟨σ, rfl⟩

/-- The `F`-vector space `G(F) = VectorGroupPoint V` has dimension `N = ∑_{i ∈ R} dim_i` over `F`
(`G ≅ 𝔾_{a, F}^N`). -/
theorem finrank_vectorGroupPoint {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) :
    Module.finrank F (VectorGroupPoint V) = totalVectorDim V := by
  let _ : MulAction Gal(E/F) R := vectorRayMulAction V
  rw [LinearEquiv.finrank_eq (vectorGroupOrbitEquiv V), Module.finrank_pi_fintype]
  have horb_dim : ∀ θ : BoundaryRayOrbit V,
      Module.finrank F (Fin (V.dim θ.out) → rayOrbitField V θ.out) =
        ∑ i ∈ univ.filter (fun i : R => rayOrbMk V i = θ), V.dim i := by
    intro θ
    rw [Module.finrank_pi_fintype, sum_const, card_fin, smul_eq_mul]
    have hcard_orb :
        Module.finrank F (rayOrbitField V θ.out) =
          (univ.filter (fun i : R => rayOrbMk V i = θ)).card := by
      have htower := Module.finrank_mul_finrank F (rayOrbitField V θ.out) E
      rw [IntermediateField.finrank_fixedField_eq_card (rayStabilizer V θ.out)] at htower
      have hgal : Module.finrank F E = Nat.card Gal(E/F) :=
        (IsGalois.card_aut_eq_finrank F E).symm
      rw [hgal] at htower
      have hos :=
        MulAction.card_orbit_mul_card_stabilizer_eq_card_group Gal(E/F) θ.out
      simp_rw [← Nat.card_eq_fintype_card] at hos
      have hstab_eq :
          Nat.card (MulAction.stabilizer Gal(E/F) θ.out) = Nat.card (rayStabilizer V θ.out) := rfl
      rw [hstab_eq] at hos
      have hstab_pos : 0 < Nat.card (rayStabilizer V θ.out) := Nat.card_pos
      have heq_card :
          Module.finrank F (rayOrbitField V θ.out) =
            Nat.card (MulAction.orbit Gal(E/F) θ.out) :=
        Nat.eq_of_mul_eq_mul_right hstab_pos (htower.trans hos.symm)
      rw [heq_card]
      have hset :
          MulAction.orbit Gal(E/F) θ.out =
            (↑(univ.filter (fun i : R => rayOrbMk V i = θ)) : Set R) := by
        ext i
        simp only [MulAction.mem_orbit_iff, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨σ, rfl⟩
          exact (rayOrbMk_rayAct V σ θ.out).trans (Quotient.out_eq θ)
        · exact exists_rayAct_out_eq V
      rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    rw [hcard_orb, mul_comm]
    calc
      (univ.filter (fun i : R => rayOrbMk V i = θ)).card * V.dim θ.out
          = ∑ _i ∈ univ.filter (fun i : R => rayOrbMk V i = θ), V.dim θ.out := by
            rw [sum_const, smul_eq_mul]
      _ = ∑ i ∈ univ.filter (fun i : R => rayOrbMk V i = θ), V.dim i := by
            refine sum_congr rfl fun i hi => ?_
            rw [mem_filter] at hi
            obtain ⟨σ, rfl⟩ := exists_rayAct_out_eq V hi.2
            exact (V.dim_gal σ θ.out).symm
  simp_rw [horb_dim]
  rw [Finset.sum_fiberwise univ (rayOrbMk V)]
  rfl

/-- The Picard rank `rank Pic(X) = dim_ℚ (⊕_{i ∈ R} ℚ[D_i])^{Gal(E/F)}` equals `#(R / Gal(E/F))`. -/
theorem vectorPicardRank_eq_boundaryOrbitCount {F E R : Type*} [Field F] [Field E]
    [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) :
    vectorPicardRank V = boundaryOrbitCount V :=
  vectorPicardRank_eq_boundaryOrbitCount_aux V

/-! ## 2. Quasi-Campana Specializations and Moerman Theorem 1.7 Exponent Evaluations -/

private def rayOrbitFilter {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R) (i : R) :
    Finset R :=
  univ.filter (fun j : R => ∃ σ : Gal(E/F), V.rayAct σ i = j)

private lemma mem_rayOrbitFilter_iff {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R) (i j : R) :
    j ∈ rayOrbitFilter V i ↔ rayOrbMk V j = rayOrbMk V i := by
  let _ : MulAction Gal(E/F) R := vectorRayMulAction V
  simp only [rayOrbitFilter, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨σ, rfl⟩
    exact rayOrbMk_rayAct V σ i
  · intro h
    have hrel : MulAction.orbitRel Gal(E/F) R j i := Quotient.exact h
    obtain ⟨σ, hσ⟩ := hrel
    exact ⟨σ, hσ⟩

private lemma rayOrbitFilter_eq_filter_rayOrbMk {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    (θ : BoundaryRayOrbit V) :
    rayOrbitFilter V θ.out = univ.filter (fun j : R => rayOrbMk V j = θ) := by
  have hout : rayOrbMk V θ.out = θ := by
    let _ : MulAction Gal(E/F) R := vectorRayMulAction V
    exact Quotient.out_eq θ
  ext j
  rw [mem_rayOrbitFilter_iff, hout, mem_filter]
  simp

private lemma orbitSum_galois_shift {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    (σ : Gal(E/F)) (k : R → ℕ) (i : R) :
    (∑ j ∈ rayOrbitFilter V i, k (V.rayAct σ⁻¹ j)) =
      ∑ j ∈ rayOrbitFilter V (V.rayAct σ⁻¹ i), k j := by
  refine sum_bij (fun j _ => V.rayAct σ⁻¹ j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [mem_rayOrbitFilter_iff] at hj ⊢
    rw [rayOrbMk_rayAct, rayOrbMk_rayAct]
    exact hj
  · intro j₁ _ j₂ _ h
    exact (V.rayAct σ⁻¹).injective h
  · intro j hj
    refine ⟨V.rayAct σ j, ?_, ?_⟩
    · rw [mem_rayOrbitFilter_iff] at hj ⊢
      rw [rayOrbMk_rayAct] at hj ⊢
      exact hj
    · rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply]
  · intros; rfl

private lemma orbitSum_singleRayVec {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    (i₀ i : R) :
    (∑ j ∈ rayOrbitFilter V i, singleRayVec i₀ (m i₀) j) =
      if i₀ ∈ rayOrbitFilter V i then m i else 0 := by
  unfold singleRayVec
  rw [Finset.sum_ite_eq' (rayOrbitFilter V i) i₀ (fun _ => m i₀)]
  split_ifs with h
  · rw [rayOrbitFilter, mem_filter] at h
    obtain ⟨_, σ, rfl⟩ := h
    exact hm_gal σ i
  · rfl

private lemma weighted_sum_eq_sum_orbits {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    (k : R → ℕ) :
    (∑ i : R, (k i : ℚ) / (m i : ℚ)) =
      ∑ θ : BoundaryRayOrbit V,
        ((∑ j ∈ rayOrbitFilter V θ.out, k j : ℕ) : ℚ) / (m θ.out : ℚ) := by
  rw [← Finset.sum_fiberwise univ (rayOrbMk V)]
  refine sum_congr rfl fun θ _ => ?_
  rw [rayOrbitFilter_eq_filter_rayOrbMk, Nat.cast_sum, Finset.sum_div]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_filter] at hj
  obtain ⟨σ, rfl⟩ := exists_rayAct_out_eq V hj.2
  rw [hm_gal σ θ.out]

/-- `campanaVectorSet V m` satisfies Moerman's quasi-Campana axioms (`Definition 6.1`). -/
theorem quasiCampana_campanaVectorSet {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i) :
    QuasiCampanaVectorSet V m (campanaVectorSet V m) where
  zero_mem _ := Or.inl (by simp)
  galois_invariant σ {k} hk i := by
    change (∑ j ∈ rayOrbitFilter V i, k (V.rayAct σ⁻¹ j)) = 0 ∨
      m i ≤ ∑ j ∈ rayOrbitFilter V i, k (V.rayAct σ⁻¹ j)
    rw [orbitSum_galois_shift, ← hm_gal σ⁻¹ i]
    exact hk (V.rayAct σ⁻¹ i)
  single_ray_mem i₀ i := by
    change (∑ j ∈ rayOrbitFilter V i, singleRayVec i₀ (m i₀) j) = 0 ∨
      m i ≤ ∑ j ∈ rayOrbitFilter V i, singleRayVec i₀ (m i₀) j
    rw [orbitSum_singleRayVec V hm_gal]
    split_ifs
    · exact Or.inr le_rfl
    · exact Or.inl rfl
  weight_ge_one {k} hk hne := by
    have hex : ∃ i₀ : R, k i₀ ≠ 0 := by
      by_contra! hall
      exact hne (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    rw [weighted_sum_eq_sum_orbits V hm_gal]
    let θ₀ := rayOrbMk V i₀
    have hnonneg : ∀ θ : BoundaryRayOrbit V,
        (0 : ℚ) ≤ ((∑ j ∈ rayOrbitFilter V θ.out, k j : ℕ) : ℚ) / (m θ.out : ℚ) :=
      fun _ => by positivity
    refine le_trans ?_ (Finset.single_le_sum (fun θ _ => hnonneg θ) (mem_univ θ₀))
    have hmem : i₀ ∈ rayOrbitFilter V θ₀.out := by
      rw [rayOrbitFilter_eq_filter_rayOrbMk, mem_filter]
      exact ⟨mem_univ _, rfl⟩
    have hsum_pos : 0 < ∑ j ∈ rayOrbitFilter V θ₀.out, k j :=
      lt_of_lt_of_le (Nat.pos_of_ne_zero hi₀) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem)
    rcases hk θ₀.out with hzero | hge
    · exact absurd hzero hsum_pos.ne'
    · have hm_pos' : (0 : ℚ) < (m θ₀.out : ℚ) := by exact_mod_cast hm_pos θ₀.out
      rw [one_le_div hm_pos']
      exact_mod_cast hge

/-- `darmonVectorSet V m` satisfies Moerman's quasi-Campana axioms (`Definition 6.1`). -/
theorem quasiCampana_darmonVectorSet {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i) :
    QuasiCampanaVectorSet V m (darmonVectorSet V m) where
  zero_mem _ := by simp
  galois_invariant σ {k} hk i := by
    change m i ∣ ∑ j ∈ rayOrbitFilter V i, k (V.rayAct σ⁻¹ j)
    rw [orbitSum_galois_shift, ← hm_gal σ⁻¹ i]
    exact hk (V.rayAct σ⁻¹ i)
  single_ray_mem i₀ i := by
    change m i ∣ ∑ j ∈ rayOrbitFilter V i, singleRayVec i₀ (m i₀) j
    rw [orbitSum_singleRayVec V hm_gal]
    split_ifs
    · exact dvd_refl _
    · exact dvd_zero _
  weight_ge_one {k} hk hne := by
    have hex : ∃ i₀ : R, k i₀ ≠ 0 := by
      by_contra! hall
      exact hne (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    rw [weighted_sum_eq_sum_orbits V hm_gal]
    let θ₀ := rayOrbMk V i₀
    have hnonneg : ∀ θ : BoundaryRayOrbit V,
        (0 : ℚ) ≤ ((∑ j ∈ rayOrbitFilter V θ.out, k j : ℕ) : ℚ) / (m θ.out : ℚ) :=
      fun _ => by positivity
    refine le_trans ?_ (Finset.single_le_sum (fun θ _ => hnonneg θ) (mem_univ θ₀))
    have hmem : i₀ ∈ rayOrbitFilter V θ₀.out := by
      rw [rayOrbitFilter_eq_filter_rayOrbMk, mem_filter]
      exact ⟨mem_univ _, rfl⟩
    have hsum_pos : 0 < ∑ j ∈ rayOrbitFilter V θ₀.out, k j :=
      lt_of_lt_of_le (Nat.pos_of_ne_zero hi₀) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem)
    have hge : m θ₀.out ≤ ∑ j ∈ rayOrbitFilter V θ₀.out, k j :=
      Nat.le_of_dvd hsum_pos (hk θ₀.out)
    have hm_pos' : (0 : ℚ) < (m θ₀.out : ℚ) := by exact_mod_cast hm_pos θ₀.out
    rw [one_le_div hm_pos']
    exact_mod_cast hge

/-- `weakCampanaVectorSet m` satisfies Moerman's quasi-Campana axioms (`Definition 6.1`). -/
theorem quasiCampana_weakCampanaVectorSet {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i) :
    QuasiCampanaVectorSet V m (weakCampanaVectorSet m) where
  zero_mem := Or.inl fun _ _ => rfl
  galois_invariant σ {k} hk := by
    rcases hk with hzero | hge
    · refine Or.inl fun i hi => hzero (V.rayAct σ⁻¹ i) ?_
      rwa [hm_gal σ⁻¹ i]
    · refine Or.inr (le_trans hge (le_of_eq ?_))
      symm
      refine sum_bij (fun i _ => V.rayAct σ⁻¹ i) ?_ ?_ ?_ ?_
      · intro i hi
        rw [mem_filter] at hi ⊢
        refine ⟨mem_univ _, ?_⟩
        rw [hm_gal σ⁻¹ i]
        exact hi.2
      · intro i₁ _ i₂ _ h
        exact (V.rayAct σ⁻¹).injective h
      · intro j hj
        rw [mem_filter] at hj
        refine ⟨V.rayAct σ j, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · rw [hm_gal σ j]
          exact hj.2
        · rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply]
      · intro i _
        rw [hm_gal σ⁻¹ i]
  single_ray_mem i₀ := by
    by_cases hm1 : m i₀ = 1
    · refine Or.inl fun i hi => ?_
      unfold singleRayVec
      split_ifs with heq
      · subst heq; exact absurd hm1 hi
      · rfl
    · refine Or.inr ?_
      have hmem : i₀ ∈ univ.filter (fun i : R => m i ≠ 1) :=
        mem_filter.mpr ⟨mem_univ _, hm1⟩
      have hnonneg : ∀ i ∈ univ.filter (fun i : R => m i ≠ 1),
          (0 : ℚ) ≤ (singleRayVec i₀ (m i₀) i : ℚ) / (m i : ℚ) := fun _ _ => by positivity
      refine le_trans ?_ (Finset.single_le_sum hnonneg hmem)
      unfold singleRayVec
      simp only [ite_true]
      have hm_ne : (m i₀ : ℚ) ≠ 0 := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mp (hm_pos i₀)
      rw [div_self hm_ne]
  weight_ge_one {k} hk hne := by
    rcases hk with hzero | hge
    · have hex : ∃ i₀ : R, k i₀ ≠ 0 := by
        by_contra! hall
        exact hne (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      have hm1 : m i₀ = 1 := by
        by_contra hne1
        exact hi₀ (hzero i₀ hne1)
      have hnonneg : ∀ i : R, (0 : ℚ) ≤ (k i : ℚ) / (m i : ℚ) := fun _ => by positivity
      refine le_trans ?_ (Finset.single_le_sum (fun i _ => hnonneg i) (mem_univ i₀))
      rw [hm1, Nat.cast_one, div_one]
      exact_mod_cast Nat.pos_of_ne_zero hi₀
    · refine le_trans hge ?_
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity

private lemma isCriticalMultiRay_campana_iff {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i) (w : R → ℕ) :
    IsCriticalMultiRayVec m (campanaVectorSet V m) w ↔ IsSingleOrbitCriticalVec V m w := by
  constructor
  · rintro ⟨⟨hw_mem, hw_sum⟩, hw_not_single⟩
    refine ⟨hw_sum, hw_not_single, ?_⟩
    have hw_ne : w ≠ 0 := by
      rintro rfl
      simp at hw_sum
    have hex : ∃ i₀ : R, w i₀ ≠ 0 := by
      by_contra! hall
      exact hw_ne (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    refine ⟨i₀, fun j hj => ?_⟩
    by_contra hnot
    let θ₀ := rayOrbMk V i₀
    let θ₁ := rayOrbMk V j
    have hθ_ne : θ₀ ≠ θ₁ := by
      intro heq
      have hm : j ∈ rayOrbitFilter V i₀ :=
        (mem_rayOrbitFilter_iff V i₀ j).mpr heq.symm
      rw [rayOrbitFilter, mem_filter] at hm
      exact hnot hm.2
    have hge_orb : ∀ {i : R}, w i ≠ 0 →
        (1 : ℚ) ≤ ((∑ r ∈ rayOrbitFilter V (rayOrbMk V i).out, w r : ℕ) : ℚ) /
          (m (rayOrbMk V i).out : ℚ) := by
      intro i hi
      have hmem_i : i ∈ rayOrbitFilter V (rayOrbMk V i).out := by
        rw [rayOrbitFilter_eq_filter_rayOrbMk, mem_filter]
        exact ⟨mem_univ _, rfl⟩
      have hpos : 0 < ∑ r ∈ rayOrbitFilter V (rayOrbMk V i).out, w r :=
        lt_of_lt_of_le (Nat.pos_of_ne_zero hi)
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem_i)
      rcases hw_mem (rayOrbMk V i).out with hz | hle
      · exact absurd hz hpos.ne'
      · have hm_p : (0 : ℚ) < (m (rayOrbMk V i).out : ℚ) :=
          by exact_mod_cast hm_pos (rayOrbMk V i).out
        rw [one_le_div hm_p]
        exact_mod_cast hle
    have hsum2 : (2 : ℚ) ≤ ∑ θ : BoundaryRayOrbit V,
        ((∑ r ∈ rayOrbitFilter V θ.out, w r : ℕ) : ℚ) / (m θ.out : ℚ) := by
      have hpair : ({θ₀, θ₁} : Finset (BoundaryRayOrbit V)) ⊆ univ := subset_univ _
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hpair fun _ _ _ => by positivity)
      rw [Finset.sum_pair hθ_ne]
      linarith [hge_orb hi₀, hge_orb hj]
    rw [← weighted_sum_eq_sum_orbits V hm_gal, hw_sum] at hsum2
    norm_num at hsum2
  · rintro ⟨hw_sum, hw_not_single, i₀, hsupp⟩
    refine ⟨⟨?_, hw_sum⟩, hw_not_single⟩
    intro i
    change (∑ j ∈ rayOrbitFilter V i, w j) = 0 ∨ m i ≤ ∑ j ∈ rayOrbitFilter V i, w j
    by_cases horb : rayOrbMk V i = rayOrbMk V i₀
    · refine Or.inr ?_
      have hfull : (∑ j ∈ rayOrbitFilter V i, (w j : ℚ) / (m j : ℚ)) = 1 := by
        rw [← hw_sum]
        refine Finset.sum_subset (subset_univ _) fun j _ hj => ?_
        have hzj : w j = 0 := by
          by_contra hnz
          obtain ⟨σ, rfl⟩ := hsupp j hnz
          apply hj
          rw [mem_rayOrbitFilter_iff, rayOrbMk_rayAct, horb]
        simp [hzj]
      have hsame_m : ∀ j ∈ rayOrbitFilter V i, m j = m i := by
        intro j hj
        rw [rayOrbitFilter, mem_filter] at hj
        obtain ⟨_, σ, rfl⟩ := hj
        exact hm_gal σ i
      have hrew : (∑ j ∈ rayOrbitFilter V i, (w j : ℚ) / (m j : ℚ)) =
          ((∑ j ∈ rayOrbitFilter V i, w j : ℕ) : ℚ) / (m i : ℚ) := by
        rw [Nat.cast_sum, Finset.sum_div]
        refine sum_congr rfl fun j hj => ?_
        rw [hsame_m j hj]
      rw [hrew] at hfull
      have hm_ne : (m i : ℚ) ≠ 0 := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mp (hm_pos i)
      have heq_q : ((∑ j ∈ rayOrbitFilter V i, w j : ℕ) : ℚ) = (m i : ℚ) :=
        (div_eq_iff hm_ne).mp hfull |>.trans (one_mul _)
      exact (Nat.cast_injective (R := ℚ) heq_q).ge
    · refine Or.inl (Finset.sum_eq_zero fun j hj => ?_)
      by_contra hnz
      obtain ⟨σ, rfl⟩ := hsupp j hnz
      rw [mem_rayOrbitFilter_iff, rayOrbMk_rayAct] at hj
      exact horb hj.symm

private lemma isCriticalMultiRay_darmon_iff {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i) (w : R → ℕ) :
    IsCriticalMultiRayVec m (darmonVectorSet V m) w ↔ IsSingleOrbitCriticalVec V m w := by
  rw [← isCriticalMultiRay_campana_iff V hm_pos hm_gal]
  constructor
  · rintro ⟨⟨hw_mem, hw_sum⟩, hw_not_single⟩
    refine ⟨⟨fun i => ?_, hw_sum⟩, hw_not_single⟩
    change (∑ j ∈ rayOrbitFilter V i, w j) = 0 ∨ m i ≤ ∑ j ∈ rayOrbitFilter V i, w j
    by_cases hz : (∑ j ∈ rayOrbitFilter V i, w j) = 0
    · exact Or.inl hz
    · exact Or.inr (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) (hw_mem i))
  · intro h
    obtain ⟨hw_sum, hw_not_single, i₀, hsupp⟩ :=
      (isCriticalMultiRay_campana_iff V hm_pos hm_gal w).mp h
    refine ⟨⟨fun i => ?_, hw_sum⟩, hw_not_single⟩
    change m i ∣ ∑ j ∈ rayOrbitFilter V i, w j
    by_cases horb : rayOrbMk V i = rayOrbMk V i₀
    · have hfull : (∑ j ∈ rayOrbitFilter V i, (w j : ℚ) / (m j : ℚ)) = 1 := by
        rw [← hw_sum]
        refine Finset.sum_subset (subset_univ _) fun j _ hj => ?_
        have hzj : w j = 0 := by
          by_contra hnz
          obtain ⟨σ, rfl⟩ := hsupp j hnz
          apply hj
          rw [mem_rayOrbitFilter_iff, rayOrbMk_rayAct, horb]
        simp [hzj]
      have hrew : (∑ j ∈ rayOrbitFilter V i, (w j : ℚ) / (m j : ℚ)) =
          ((∑ j ∈ rayOrbitFilter V i, w j : ℕ) : ℚ) / (m i : ℚ) := by
        rw [Nat.cast_sum, Finset.sum_div]
        refine sum_congr rfl fun j hj => ?_
        rw [rayOrbitFilter, mem_filter] at hj
        obtain ⟨_, σ, rfl⟩ := hj
        rw [hm_gal σ i]
      rw [hrew] at hfull
      have hm_ne : (m i : ℚ) ≠ 0 := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mp (hm_pos i)
      have heq_q : ((∑ j ∈ rayOrbitFilter V i, w j : ℕ) : ℚ) = (m i : ℚ) :=
        (div_eq_iff hm_ne).mp hfull |>.trans (one_mul _)
      rw [Nat.cast_injective (R := ℚ) heq_q]
    · have hz : (∑ j ∈ rayOrbitFilter V i, w j) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        by_contra hnz
        obtain ⟨σ, rfl⟩ := hsupp j hnz
        rw [mem_rayOrbitFilter_iff, rayOrbMk_rayAct] at hj
        exact horb hj.symm
      rw [hz]
      exact dvd_zero _

private lemma isCriticalMultiRay_weakCampana_iff {R : Type*} [Fintype R] [DecidableEq R]
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i) (w : R → ℕ) :
    IsCriticalMultiRayVec m (weakCampanaVectorSet m) w ↔ IsAllCriticalVec m w := by
  constructor
  · rintro ⟨⟨_, hw_sum⟩, hw_not_single⟩
    exact ⟨hw_sum, hw_not_single⟩
  · rintro ⟨hw_sum, hw_not_single⟩
    refine ⟨⟨?_, hw_sum⟩, hw_not_single⟩
    have hno_m1 : ∀ i : R, m i = 1 → w i = 0 := by
      intro i₀ hm1
      by_contra hnz
      have hge1 : (1 : ℚ) ≤ (w i₀ : ℚ) / (m i₀ : ℚ) := by
        rw [hm1, Nat.cast_one, div_one]
        exact_mod_cast Nat.pos_of_ne_zero hnz
      have hall_zero : ∀ j : R, j ≠ i₀ → w j = 0 := by
        intro j hj
        by_contra hnz_j
        have hj_pos : (0 : ℚ) < (w j : ℚ) / (m j : ℚ) := by
          have hw_p : (0 : ℚ) < (w j : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hnz_j
          have hm_p : (0 : ℚ) < (m j : ℚ) := by exact_mod_cast hm_pos j
          exact div_pos hw_p hm_p
        have hpair : ({i₀, j} : Finset R) ⊆ univ := subset_univ _
        have hsum_gt : (1 : ℚ) < ∑ r : R, (w r : ℚ) / (m r : ℚ) := by
          refine lt_of_lt_of_le ?_
            (Finset.sum_le_sum_of_subset_of_nonneg hpair fun _ _ _ => by positivity)
          rw [Finset.sum_pair hj.symm]
          linarith
        linarith
      have hsum_i₀ : (w i₀ : ℚ) / (m i₀ : ℚ) = 1 := by
        rw [← hw_sum]
        symm
        exact Finset.sum_eq_single i₀
          (fun j _ hj => by simp [hall_zero j hj])
          (fun h => absurd (mem_univ i₀) h)
      rw [hm1, Nat.cast_one, div_one] at hsum_i₀
      have hw_i₀ : w i₀ = 1 := Nat.cast_injective (R := ℚ) hsum_i₀
      apply hw_not_single i₀
      ext j
      unfold singleRayVec
      by_cases hji : j = i₀
      · subst hji; simp [hw_i₀, hm1]
      · simp [hji, hall_zero j hji]
    refine Or.inr ?_
    have heq_sum :
        (∑ i ∈ univ.filter (fun i : R => m i ≠ 1), (w i : ℚ) / (m i : ℚ)) =
          ∑ i : R, (w i : ℚ) / (m i : ℚ) := by
      refine Finset.sum_subset (subset_univ _) fun i _ hi => ?_
      rw [mem_filter] at hi
      have hmi : m i = 1 := by
        by_contra hne
        exact hi ⟨mem_univ i, hne⟩
      simp [hno_m1 i hmi]
    rw [heq_sum, hw_sum]

private lemma moermanVectorLogExponent_campana {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i) :
    moermanVectorLogExponent V m (campanaVectorSet V m) =
      vectorPicardRank V + singleOrbitCriticalOrbitCount V m := by
  unfold moermanVectorLogExponent criticalMultiRayOrbitCount singleOrbitCriticalOrbitCount
  have hset : {w : R → ℕ | IsCriticalMultiRayVec m (campanaVectorSet V m) w} =
      {w : R → ℕ | IsSingleOrbitCriticalVec V m w} := by
    ext w
    exact isCriticalMultiRay_campana_iff V hm_pos hm_gal w
  rw [hset]

private lemma moermanVectorLogExponent_darmon {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i) :
    moermanVectorLogExponent V m (darmonVectorSet V m) =
      vectorPicardRank V + singleOrbitCriticalOrbitCount V m := by
  unfold moermanVectorLogExponent criticalMultiRayOrbitCount singleOrbitCriticalOrbitCount
  have hset : {w : R → ℕ | IsCriticalMultiRayVec m (darmonVectorSet V m) w} =
      {w : R → ℕ | IsSingleOrbitCriticalVec V m w} := by
    ext w
    exact isCriticalMultiRay_darmon_iff V hm_pos hm_gal w
  rw [hset]

private lemma moermanVectorLogExponent_weakCampana {F E R : Type*} [Field F] [Field E]
    [Algebra F E] [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i) :
    moermanVectorLogExponent V m (weakCampanaVectorSet m) =
      vectorPicardRank V + allCriticalOrbitCount V m := by
  unfold moermanVectorLogExponent criticalMultiRayOrbitCount allCriticalOrbitCount
  have hset : {w : R → ℕ | IsCriticalMultiRayVec m (weakCampanaVectorSet m) w} =
      {w : R → ℕ | IsAllCriticalVec m w} := by
    ext w
    exact isCriticalMultiRay_weakCampana_iff hm_pos w
  rw [hset]

/-! ## 3. Main Counting Theorems: Power-Saving Asymptotics and Exact §8 Tamagawa Constant -/

/-- **Power-saving Log-Manin asymptotics and formalized §8 Tamagawa leading constant for
quasi-Campana `𝓜`-points on Galois-twisted multi-projective vector-group compactifications**:
Let `E / F` be a Galois extension of number fields, `V` a multi-projective equivariant
compactification datum representing `X = (∏_{i ∈ R} ℙ_E^{dim_i})^{Gal(E/F)} ⊃ G ≅ 𝔾_{a, F}^N`
(`N = ∑_{i ∈ R} dim_i ≥ 1`), `m : R → ℕ` (`m_i ≥ 1`) `Gal(E/F)`-invariant orbifold weights,
`(lam, a)` an adjoint-rigid polarization (`a > 0`, `λ_i > 0`, `a λ_i = dim_i + 1 / m_i`, i.e., a
positive scalar multiple `L_λ = a⁻¹ (-(K_X + D_m))` of the log-anticanonical class, since the
boundary is movable) equipped
with the Fubini–Study / projective Weil adelic height `H_λ`, `M_mult ⊆ ℕ^R` any quasi-Campana
multiplicity set (not required to be a monoid), and `S` any finite set of places of `F` containing
all archimedean places and all finite places ramified in `E / F`. Then `dim_F G(F) = N`,
`rank Pic(X) = #(R / Gal(E/F))`, `H_λ` satisfies Northcott finiteness on `G(F)`, the formalized §8
Tamagawa constant `c = moermanVectorLeadingConstant V hm_gal lam a hM S` is strictly positive, and
there exist `P ∈ ℝ[X]` of exact degree `moermanVectorLogExponent V m M_mult - 1` with
`P.leadingCoeff = c` and constants `δ > 0`, `C > 0` such that
`|N(B) - B^a P(log B)| ≤ C B^{a - δ}` for all `B ≥ 2` (proving Moerman's Conjecture 1.4,
`arXiv:2512.07654v3`, with `P.leadingCoeff = moermanVectorLeadingConstant ...`, for `(X, 𝓜, 𝓛_λ)`). -/
theorem vector_group_quasi_campana_manin_power_saving
    {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R] [Nonempty R]
    (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    {lam : R → ℝ} {a : ℝ} (h_pol : IsAdjointRigidPolarization V m lam a)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    {S : Set (Place F)} (hS_fin : S.Finite) (hS_bad : vectorBadPlaces F E ≤ S) :
    Module.finrank F (VectorGroupPoint V) = totalVectorDim V ∧
    vectorPicardRank V = boundaryOrbitCount V ∧
    (∀ B : ℝ, {x : VectorGroupPoint V | vectorAdelicHeight V lam x ≤ B}.Finite) ∧
    0 < moermanVectorLeadingConstant V hm_gal lam a hM S ∧
    ∃ (P : Polynomial ℝ) (δ C : ℝ),
      P.natDegree = moermanVectorLogExponent V m M_mult - 1 ∧
      P.leadingCoeff = moermanVectorLeadingConstant V hm_gal lam a hM S ∧
      0 < δ ∧ 0 < C ∧
      ∀ ⦃B : ℝ⦄, 2 ≤ B →
        |(vectorMPointCount V lam M_mult S B : ℝ) - B ^ a * P.eval (Real.log B)| ≤
          C * B ^ (a - δ) :=
  ⟨finrank_vectorGroupPoint V, vectorPicardRank_eq_boundaryOrbitCount V,
    vector_group_m_point_tauberian_exact_constant V hm_pos hm_gal h_pol hM hS_fin hS_bad⟩

/-- **Leading-term Manin asymptotic with Moerman's §8 Tamagawa constant** (`Conjecture 1.4` in
asymptotic ratio form): `N(B) / (c · B^a · (log B)^{b - 1}) → 1` as `B → ∞`, where
`c = moermanVectorLeadingConstant V hm_gal lam a hM S > 0` and
`b = moermanVectorLogExponent V m M_mult`. -/
theorem vector_group_quasi_campana_manin_asymptotic
    {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R] [Nonempty R]
    (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    {lam : R → ℝ} {a : ℝ} (h_pol : IsAdjointRigidPolarization V m lam a)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    {S : Set (Place F)} (hS_fin : S.Finite) (hS_bad : vectorBadPlaces F E ≤ S) :
    let c := moermanVectorLeadingConstant V hm_gal lam a hM S
    let b := moermanVectorLogExponent V m M_mult
    0 < c ∧
    Tendsto
      (fun B : ℝ => (vectorMPointCount V lam M_mult S B : ℝ) /
        (c * B ^ a * (Real.log B) ^ (b - 1)))
      atTop (nhds 1) := by
  obtain ⟨_, _, _, hc_pos, P, δ, C, hdeg, hlc, hδ, hC, hbound⟩ :=
    vector_group_quasi_campana_manin_power_saving V hm_pos hm_gal h_pol hM hS_fin hS_bad
  set c := moermanVectorLeadingConstant V hm_gal lam a hM S
  set d := moermanVectorLogExponent V m M_mult - 1
  refine ⟨hc_pos, ?_⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have herr_tendsto :
      Tendsto
        (fun B : ℝ => ((vectorMPointCount V lam M_mult S B : ℝ) - B ^ a * P.eval (Real.log B)) /
          (c * B ^ a * (Real.log B) ^ d))
        atTop (nhds 0) := by
    have hmaj :
        Tendsto (fun B : ℝ => (C / (c * (Real.log 2) ^ d)) * B ^ (-δ)) atTop (nhds 0) := by
      simpa only [mul_zero] using
        (tendsto_rpow_neg_atTop hδ).const_mul (C / (c * (Real.log 2) ^ d))
    refine squeeze_zero_norm' ?_ hmaj
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with B hB
    have hB_pos : 0 < B := lt_of_lt_of_le (by norm_num) hB
    have hlogB_ge : Real.log 2 ≤ Real.log B := Real.log_le_log (by norm_num) hB
    have hlogB_pos : 0 < Real.log B := lt_of_lt_of_le hlog2_pos hlogB_ge
    have hpow_le : (Real.log 2) ^ d ≤ (Real.log B) ^ d :=
      pow_le_pow_left₀ hlog2_pos.le hlogB_ge d
    have hBa_pos : 0 < B ^ a := Real.rpow_pos_of_pos hB_pos a
    have hden_pos : 0 < c * B ^ a * (Real.log B) ^ d := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
    calc
      |(vectorMPointCount V lam M_mult S B : ℝ) - B ^ a * P.eval (Real.log B)| /
          (c * B ^ a * (Real.log B) ^ d)
          ≤ (C * B ^ (a - δ)) / (c * B ^ a * (Real.log 2) ^ d) := by
            have hden2_pos : 0 < c * B ^ a * (Real.log 2) ^ d := by positivity
            exact div_le_div₀ (by positivity) (hbound hB) hden2_pos
              (mul_le_mul_of_nonneg_left hpow_le (by positivity))
      _ = (C / (c * (Real.log 2) ^ d)) * (B ^ (a - δ) / B ^ a) := by ring
      _ = (C / (c * (Real.log 2) ^ d)) * B ^ (-δ) := by
            rw [← Real.rpow_sub hB_pos]
            ring_nf
  have hpoly_x :
      Tendsto (fun x : ℝ => P.eval x / (c * x ^ d)) atTop (nhds 1) := by
    have hlow :
        Tendsto (fun x : ℝ => ∑ k ∈ range d, (P.coeff k / c) * (x ^ (d - k))⁻¹)
          atTop (nhds 0) := by
      have h0 : (∑ _k ∈ range d, (0 : ℝ)) = 0 := Finset.sum_const_zero
      rw [← h0]
      exact tendsto_finsetSum (range d) fun k hk => by
        rw [mem_range] at hk
        have hdk : d - k ≠ 0 := by omega
        have hinv : Tendsto (fun x : ℝ => (x ^ (d - k))⁻¹) atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_pow_atTop hdk)
        simpa only [mul_zero] using hinv.const_mul (P.coeff k / c)
    have hsum1 :
        Tendsto (fun x : ℝ => 1 + ∑ k ∈ range d, (P.coeff k / c) * (x ^ (d - k))⁻¹)
          atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add hlow
    refine hsum1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hxd_ne : x ^ d ≠ 0 := pow_ne_zero d hx.ne'
    have hc_ne : c ≠ 0 := hc_pos.ne'
    rw [P.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg.le), Finset.sum_range_succ,
      ← hdeg, Polynomial.coeff_natDegree, hlc, hdeg]
    rw [add_comm _ (c * x ^ d), add_div, div_self (mul_ne_zero hc_ne hxd_ne), Finset.sum_div]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    have hsplit : x ^ d = x ^ k * x ^ (d - k) := by
      rw [← pow_add, Nat.add_sub_of_le hk.le]
    rw [hsplit]
    have hxk_ne : x ^ k ≠ 0 := pow_ne_zero k hx.ne'
    have hxdk_ne : x ^ (d - k) ≠ 0 := pow_ne_zero (d - k) hx.ne'
    field_simp [hc_ne, hxk_ne, hxdk_ne]
  have hpoly_B :
      Tendsto (fun B : ℝ => P.eval (Real.log B) / (c * (Real.log B) ^ d)) atTop (nhds 1) :=
    hpoly_x.comp Real.tendsto_log_atTop
  have hcomb :
      Tendsto
        (fun B : ℝ =>
          ((vectorMPointCount V lam M_mult S B : ℝ) - B ^ a * P.eval (Real.log B)) /
            (c * B ^ a * (Real.log B) ^ d) +
          P.eval (Real.log B) / (c * (Real.log B) ^ d))
        atTop (nhds 1) := by
    simpa using herr_tendsto.add hpoly_B
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with B hB
  have hB_pos : 0 < B := lt_of_lt_of_le (by norm_num) hB
  have hBa_ne : B ^ a ≠ 0 := (Real.rpow_pos_of_pos hB_pos a).ne'
  have hlogB_ne : (Real.log B) ^ d ≠ 0 :=
    pow_ne_zero d (lt_of_lt_of_le hlog2_pos (Real.log_le_log (by norm_num) hB)).ne'
  have hc_ne : c ≠ 0 := hc_pos.ne'
  change _ = (vectorMPointCount V lam M_mult S B : ℝ) / (c * B ^ a * (Real.log B) ^ d)
  field_simp [hc_ne, hBa_ne, hlogB_ne]
  ring

/-- **Power-saving Log-Manin asymptotics and §8 Tamagawa constant for ordinary Campana points** on
Galois-twisted multi-projective vector-group compactifications (`campanaVectorSet V m`): extends
Pieropan–Smeets–Tanimoto–Várilly-Alvarado (*Proc. London Math. Soc.* **123** (2021), Theorems 1.2 &
9.4, which establish the leading-term asymptotic equivalence `N(B) ~ c B^a (log B)^{b - 1}` in the
split / strict-normal-crossings-over-`F` case) both to non-split Galois-twisted boundaries
(`|θ| ≥ 2`) with `ℬ' ≠ ∅` and jumped exponent `b = rank Pic(X) + #(ℬ' / Gal(E/F))` (Moerman,
`arXiv:2512.07654v3`, Conjecture 1.4 & Theorem 1.7) and, including in the split case, from a
leading-term asymptotic equivalence to a full log-polynomial main term `B^a P(log B)` with
power-saving error `O(B^{a - δ})`. -/
theorem vector_group_campana_manin_power_saving
    {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R] [Nonempty R]
    (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    {lam : R → ℝ} {a : ℝ} (h_pol : IsAdjointRigidPolarization V m lam a)
    {S : Set (Place F)} (hS_fin : S.Finite) (hS_bad : vectorBadPlaces F E ≤ S) :
    let hM := quasiCampana_campanaVectorSet V hm_pos hm_gal
    moermanVectorLogExponent V m (campanaVectorSet V m) =
      vectorPicardRank V + singleOrbitCriticalOrbitCount V m ∧
    0 < moermanVectorLeadingConstant V hm_gal lam a hM S ∧
    ∃ (P : Polynomial ℝ) (δ C : ℝ),
      P.natDegree = vectorPicardRank V + singleOrbitCriticalOrbitCount V m - 1 ∧
      P.leadingCoeff = moermanVectorLeadingConstant V hm_gal lam a hM S ∧
      0 < δ ∧ 0 < C ∧
      ∀ ⦃B : ℝ⦄, 2 ≤ B →
        |(vectorMPointCount V lam (campanaVectorSet V m) S B : ℝ) -
            B ^ a * P.eval (Real.log B)| ≤
          C * B ^ (a - δ) := by
  let hM := quasiCampana_campanaVectorSet V hm_pos hm_gal
  have hexp := moermanVectorLogExponent_campana V hm_pos hm_gal
  obtain ⟨_, _, _, hc_pos, P, δ, C, hdeg, hlc, hδ, hC, hbound⟩ :=
    vector_group_quasi_campana_manin_power_saving V hm_pos hm_gal h_pol hM hS_fin hS_bad
  rw [hexp] at hdeg
  exact ⟨hexp, hc_pos, P, δ, C, hdeg, hlc, hδ, hC, hbound⟩

/-- **Power-saving Log-Manin asymptotics and §8 Tamagawa constant for ordinary Darmon points**
(integral points on non-split multi-projective vector-group root stacks `(X, ᵐ√D)`,
`darmonVectorSet V m`): extends Ito (`arXiv:2505.02204v3`, Theorem 1.1 & Definitions 3.4–3.5; `v1`,
Theorem 1.2 & Definition 3.4, which establish the leading-term asymptotic equivalence
`N(B) ~ c B^a (log B)^{b - 1}` in the split / strict-normal-crossings-over-`F` case) both to
non-split Galois-twisted boundaries (`|θ| ≥ 2`) with jumped exponent
`b = rank Pic(X) + #(ℬ' / Gal(E/F))` (Moerman, `arXiv:2512.07654v3`, Conjecture 1.4 & Theorem 1.7)
and, including in the split case, from a leading-term asymptotic equivalence to a full
log-polynomial main term `B^a P(log B)` with power-saving error `O(B^{a - δ})`. -/
theorem vector_group_darmon_manin_power_saving
    {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R] [Nonempty R]
    (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    {lam : R → ℝ} {a : ℝ} (h_pol : IsAdjointRigidPolarization V m lam a)
    {S : Set (Place F)} (hS_fin : S.Finite) (hS_bad : vectorBadPlaces F E ≤ S) :
    let hM := quasiCampana_darmonVectorSet V hm_pos hm_gal
    moermanVectorLogExponent V m (darmonVectorSet V m) =
      vectorPicardRank V + singleOrbitCriticalOrbitCount V m ∧
    0 < moermanVectorLeadingConstant V hm_gal lam a hM S ∧
    ∃ (P : Polynomial ℝ) (δ C : ℝ),
      P.natDegree = vectorPicardRank V + singleOrbitCriticalOrbitCount V m - 1 ∧
      P.leadingCoeff = moermanVectorLeadingConstant V hm_gal lam a hM S ∧
      0 < δ ∧ 0 < C ∧
      ∀ ⦃B : ℝ⦄, 2 ≤ B →
        |(vectorMPointCount V lam (darmonVectorSet V m) S B : ℝ) -
            B ^ a * P.eval (Real.log B)| ≤
          C * B ^ (a - δ) := by
  let hM := quasiCampana_darmonVectorSet V hm_pos hm_gal
  have hexp := moermanVectorLogExponent_darmon V hm_pos hm_gal
  obtain ⟨_, _, _, hc_pos, P, δ, C, hdeg, hlc, hδ, hC, hbound⟩ :=
    vector_group_quasi_campana_manin_power_saving V hm_pos hm_gal h_pol hM hS_fin hS_bad
  rw [hexp] at hdeg
  exact ⟨hexp, hc_pos, P, δ, C, hdeg, hlc, hδ, hC, hbound⟩

/-- **Power-saving Log-Manin asymptotics and §8 Tamagawa constant for weak Campana points**
(`weakCampanaVectorSet m`, following Pieropan–Smeets–Tanimoto–Várilly-Alvarado Definition 3.3(i) and
Shute–Streeter Definition 2.9(i), which leaves zero-coefficient `m_i = 1` divisors unconstrained and
coincides with Moerman's literal Definition 3.24 whenever `m_i ≥ 2` for all `i ∈ R`): establishes
new Galois-twisted multi-projective vector-group cases of Moerman's Conjecture 1.4
(`arXiv:2512.07654v3`, Conjecture 1.4 & Theorem 1.7) with jumped exponent
`b = rank Pic(X) + #(ℬ / Gal(E/F))`—extending weak Campana asymptotics beyond Moerman's split toric
theorem over `ℚ` with polyhedral height on `T(ℚ)` (`arXiv:2512.16746v2`, Theorem 1.1 & Example 3.5)
to non-split Galois-twisted products, arbitrary number fields `F`, full additive `F`-points `G(F)`,
and Fubini–Study heights (addressing the analytic obstacle described in
Pieropan–Smeets–Tanimoto–Várilly-Alvarado, *Proc. London Math. Soc.* **123** (2021), §1.1 &
§3.2.1). -/
theorem vector_group_weak_campana_manin_power_saving
    {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R] [Nonempty R]
    (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    {lam : R → ℝ} {a : ℝ} (h_pol : IsAdjointRigidPolarization V m lam a)
    {S : Set (Place F)} (hS_fin : S.Finite) (hS_bad : vectorBadPlaces F E ≤ S) :
    let hM := quasiCampana_weakCampanaVectorSet V hm_pos hm_gal
    moermanVectorLogExponent V m (weakCampanaVectorSet m) =
      vectorPicardRank V + allCriticalOrbitCount V m ∧
    0 < moermanVectorLeadingConstant V hm_gal lam a hM S ∧
    ∃ (P : Polynomial ℝ) (δ C : ℝ),
      P.natDegree = vectorPicardRank V + allCriticalOrbitCount V m - 1 ∧
      P.leadingCoeff = moermanVectorLeadingConstant V hm_gal lam a hM S ∧
      0 < δ ∧ 0 < C ∧
      ∀ ⦃B : ℝ⦄, 2 ≤ B →
        |(vectorMPointCount V lam (weakCampanaVectorSet m) S B : ℝ) -
            B ^ a * P.eval (Real.log B)| ≤
          C * B ^ (a - δ) := by
  let hM := quasiCampana_weakCampanaVectorSet V hm_pos hm_gal
  have hexp := moermanVectorLogExponent_weakCampana V hm_pos
  obtain ⟨_, _, _, hc_pos, P, δ, C, hdeg, hlc, hδ, hC, hbound⟩ :=
    vector_group_quasi_campana_manin_power_saving V hm_pos hm_gal h_pol hM hS_fin hS_bad
  rw [hexp] at hdeg
  exact ⟨hexp, hc_pos, P, δ, C, hdeg, hlc, hδ, hC, hbound⟩

/-! ## 4. Non-Split Multi-Projective 3-Fold Satisfiability Witness (`2 < b_Campana = b_Darmon < b_weak`) -/

private abbrev WitnessCycloField : Type := CyclotomicField 3 ℚ

private instance instNeZeroThree : NeZero (3 : ℕ) := ⟨by decide⟩

private instance instIsGaloisWitnessCycloField : IsGalois ℚ WitnessCycloField := by
  let _ : IsCyclotomicExtension ({3} : Set ℕ) ℚ WitnessCycloField :=
    CyclotomicField.isCyclotomicExtension 3 ℚ
  exact IsCyclotomicExtension.isGalois ({3} : Set ℕ) ℚ WitnessCycloField

private lemma card_gal_witnessCycloField :
    Fintype.card Gal(WitnessCycloField / ℚ) = 2 := by
  let _ : IsCyclotomicExtension ({3} : Set ℕ) ℚ WitnessCycloField :=
    CyclotomicField.isCyclotomicExtension 3 ℚ
  rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  rw [IsCyclotomicExtension.finrank (n := 3) WitnessCycloField
    (Polynomial.cyclotomic.irreducible_rat (n := 3) (by decide))]
  decide

private lemma eq_of_ne_one_of_card_two {G : Type*} [Group G] [Fintype G]
    (hcard : Fintype.card G = 2) {a b : G} (ha : a ≠ 1) (hb : b ≠ 1) : a = b := by
  by_contra hab
  have h1a : (1 : G) ∉ ({a, b} : Finset G) := by
    simp [ha.symm, hb.symm]
  have hab' : a ∉ ({b} : Finset G) := by simp [hab]
  have hc3 : (insert (1 : G) ({a, b} : Finset G)).card = 3 := by
    rw [card_insert_of_notMem h1a, card_insert_of_notMem hab', card_singleton]
  have hle : (insert (1 : G) ({a, b} : Finset G)).card ≤ Fintype.card G :=
    Finset.card_le_univ _
  omega

private lemma mul_self_eq_one_of_card_two {G : Type*} [Group G] [Fintype G]
    (hcard : Fintype.card G = 2) (a : G) : a * a = 1 := by
  by_cases ha : a = 1
  · subst ha; exact mul_one 1
  · by_contra hne
    have heq : a * a = a := eq_of_ne_one_of_card_two hcard hne ha
    have ha1 : a = 1 := mul_left_cancel (heq.trans (mul_one a).symm)
    exact ha ha1

private def witnessRayAct : Gal(WitnessCycloField / ℚ) →* Equiv.Perm (Fin 3) where
  toFun σ := if σ = 1 then 1 else Equiv.swap 0 1
  map_one' := by simp
  map_mul' σ τ := by
    by_cases hσ : σ = 1
    · subst hσ; simp
    · by_cases hτ : τ = 1
      · subst hτ; simp [hσ]
      · have heq : τ = σ := eq_of_ne_one_of_card_two card_gal_witnessCycloField hτ hσ
        rw [heq]
        have hsq : σ * σ = 1 := mul_self_eq_one_of_card_two card_gal_witnessCycloField σ
        rw [hsq]
        simp [hσ, Equiv.swap_mul_self]

private def witnessCompactification :
    EquivariantVectorCompactification ℚ WitnessCycloField (Fin 3) where
  rayAct := witnessRayAct
  dim := fun _ => 1
  dim_pos := fun _ => le_rfl
  dim_gal := fun _ _ => rfl

private def wVecA : Fin 3 → ℕ := ![1, 1, 0]
private def wVecB : Fin 3 → ℕ := ![1, 0, 1]
private def wVecC : Fin 3 → ℕ := ![0, 1, 1]

private lemma witness_rayAct_two (σ : Gal(WitnessCycloField / ℚ)) :
    witnessCompactification.rayAct σ 2 = 2 := by
  change (if σ = 1 then (1 : Equiv.Perm (Fin 3)) else Equiv.swap 0 1) 2 = 2
  split_ifs <;> decide

private lemma exists_witness_nonid :
    ∃ τ : Gal(WitnessCycloField / ℚ), τ ≠ 1 :=
  Fintype.exists_ne_of_one_lt_card (by rw [card_gal_witnessCycloField]; omega) 1

private lemma witness_picardRank :
    vectorPicardRank witnessCompactification = 2 := by
  rw [vectorPicardRank_eq_boundaryOrbitCount]
  unfold boundaryOrbitCount
  rw [← Fintype.card_eq_nat_card]
  obtain ⟨τ, hτ⟩ := exists_witness_nonid
  have h01 : rayOrbMk witnessCompactification 0 = rayOrbMk witnessCompactification 1 := by
    have hact : witnessCompactification.rayAct τ 1 = 0 := by
      change (if τ = 1 then (1 : Equiv.Perm (Fin 3)) else Equiv.swap 0 1) 1 = 0
      simp [hτ]
    rw [← hact]
    exact rayOrbMk_rayAct witnessCompactification τ 1
  have h02 : rayOrbMk witnessCompactification 0 ≠ rayOrbMk witnessCompactification 2 := by
    intro heq
    let _ : MulAction Gal(WitnessCycloField / ℚ) (Fin 3) :=
      vectorRayMulAction witnessCompactification
    obtain ⟨σ, hσ⟩ : MulAction.orbitRel Gal(WitnessCycloField / ℚ) (Fin 3) 0 2 :=
      Quotient.exact heq
    change witnessCompactification.rayAct σ 2 = 0 at hσ
    rw [witness_rayAct_two σ] at hσ
    exact absurd hσ (by decide)
  have huniv : (univ : Finset (BoundaryRayOrbit witnessCompactification)) =
      {rayOrbMk witnessCompactification 0, rayOrbMk witnessCompactification 2} := by
    ext θ
    simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    let _ : MulAction Gal(WitnessCycloField / ℚ) (Fin 3) :=
      vectorRayMulAction witnessCompactification
    obtain ⟨i, rfl⟩ := Quotient.exists_rep θ
    change rayOrbMk witnessCompactification i = _ ∨ rayOrbMk witnessCompactification i = _
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inl h01.symm
    · exact Or.inr rfl
  change (univ : Finset (BoundaryRayOrbit witnessCompactification)).card = 2
  rw [huniv, card_pair h02]

private lemma witness_allCritical_iff (w : Fin 3 → ℕ) :
    IsAllCriticalVec (fun _ : Fin 3 => 2) w ↔ w = wVecA ∨ w = wVecB ∨ w = wVecC := by
  constructor
  · rintro ⟨hsum, hnot⟩
    rw [Fin.sum_univ_three] at hsum
    have hsum_nat : w 0 + w 1 + w 2 = 2 := by
      have hq : ((w 0 + w 1 + w 2 : ℕ) : ℚ) = 2 := by
        push_cast
        linarith
      exact Nat.cast_injective (R := ℚ) hq
    have h0_ne2 : w 0 ≠ 2 := by
      intro h0
      apply hnot 0
      ext i; fin_cases i <;> simp [singleRayVec] <;> omega
    have h1_ne2 : w 1 ≠ 2 := by
      intro h1
      apply hnot 1
      ext i; fin_cases i <;> simp [singleRayVec] <;> omega
    have h2_ne2 : w 2 ≠ 2 := by
      intro h2
      apply hnot 2
      ext i; fin_cases i <;> simp [singleRayVec] <;> omega
    have hcases : (w 0 = 1 ∧ w 1 = 1 ∧ w 2 = 0) ∨
        (w 0 = 1 ∧ w 1 = 0 ∧ w 2 = 1) ∨
        (w 0 = 0 ∧ w 1 = 1 ∧ w 2 = 1) := by omega
    rcases hcases with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · refine Or.inl ?_
      ext i; fin_cases i <;> simp [wVecA, h0, h1, h2]
    · refine Or.inr (Or.inl ?_)
      ext i; fin_cases i <;> simp [wVecB, h0, h1, h2]
    · refine Or.inr (Or.inr ?_)
      ext i; fin_cases i <;> simp [wVecC, h0, h1, h2]
  · rintro (rfl | rfl | rfl)
    · refine ⟨by simp [Fin.sum_univ_three, wVecA]; norm_num, fun i h => ?_⟩
      have hi := congrFun h i
      fin_cases i <;> simp [wVecA, singleRayVec] at hi
    · refine ⟨by simp [Fin.sum_univ_three, wVecB]; norm_num, fun i h => ?_⟩
      have hi := congrFun h i
      fin_cases i <;> simp [wVecB, singleRayVec] at hi
    · refine ⟨by simp [Fin.sum_univ_three, wVecC]; norm_num, fun i h => ?_⟩
      have hi := congrFun h i
      fin_cases i <;> simp [wVecC, singleRayVec] at hi

private lemma witness_singleOrbitCritical_iff (w : Fin 3 → ℕ) :
    IsSingleOrbitCriticalVec witnessCompactification (fun _ : Fin 3 => 2) w ↔ w = wVecA := by
  constructor
  · rintro ⟨hsum, hnot, i₀, hsupp⟩
    have hall : IsAllCriticalVec (fun _ : Fin 3 => 2) w := ⟨hsum, hnot⟩
    rcases (witness_allCritical_iff w).mp hall with rfl | rfl | rfl
    · rfl
    · obtain ⟨σ₀, hσ₀⟩ := hsupp 0 (by decide)
      obtain ⟨σ₂, hσ₂⟩ := hsupp 2 (by decide)
      have hi₀ : i₀ = 2 := by
        by_contra hne
        have hact : witnessCompactification.rayAct σ₂ i₀ ≠ 2 := by
          change (if σ₂ = 1 then (1 : Equiv.Perm (Fin 3)) else Equiv.swap 0 1) i₀ ≠ 2
          fin_cases i₀
          · split_ifs <;> decide
          · split_ifs <;> decide
          · exact absurd rfl hne
        exact hact hσ₂
      subst hi₀
      rw [witness_rayAct_two σ₀] at hσ₀
      exact absurd hσ₀ (by decide)
    · obtain ⟨σ₁, hσ₁⟩ := hsupp 1 (by decide)
      obtain ⟨σ₂, hσ₂⟩ := hsupp 2 (by decide)
      have hi₀ : i₀ = 2 := by
        by_contra hne
        have hact : witnessCompactification.rayAct σ₂ i₀ ≠ 2 := by
          change (if σ₂ = 1 then (1 : Equiv.Perm (Fin 3)) else Equiv.swap 0 1) i₀ ≠ 2
          fin_cases i₀
          · split_ifs <;> decide
          · split_ifs <;> decide
          · exact absurd rfl hne
        exact hact hσ₂
      subst hi₀
      rw [witness_rayAct_two σ₁] at hσ₁
      exact absurd hσ₁ (by decide)
  · rintro rfl
    obtain ⟨hsum, hnot⟩ := (witness_allCritical_iff wVecA).mpr (Or.inl rfl)
    obtain ⟨τ, hτ⟩ := exists_witness_nonid
    refine ⟨hsum, hnot, 0, fun j hj => ?_⟩
    fin_cases j
    · refine ⟨1, ?_⟩
      rw [map_one]
      rfl
    · refine ⟨τ, ?_⟩
      change (if τ = 1 then (1 : Equiv.Perm (Fin 3)) else Equiv.swap 0 1) 0 = 1
      simp [hτ]
    · exact absurd rfl hj

private lemma witness_singleOrbitCriticalOrbitCount :
    singleOrbitCriticalOrbitCount witnessCompactification (fun _ : Fin 3 => 2) = 1 := by
  unfold singleOrbitCriticalOrbitCount
  let _ : MulAction Gal(WitnessCycloField / ℚ) (Fin 3 → ℕ) :=
    vectorMultMulAction witnessCompactification
  have hset : {w : Fin 3 → ℕ |
      IsSingleOrbitCriticalVec witnessCompactification (fun _ : Fin 3 => 2) w} = {wVecA} := by
    ext w
    simp [witness_singleOrbitCritical_iff]
  rw [hset, Set.image_singleton, Nat.card_unique]

private lemma witness_allCriticalOrbitCount :
    allCriticalOrbitCount witnessCompactification (fun _ : Fin 3 => 2) = 2 := by
  unfold allCriticalOrbitCount
  let _ : MulAction Gal(WitnessCycloField / ℚ) (Fin 3 → ℕ) :=
    vectorMultMulAction witnessCompactification
  let qMk := Quotient.mk (MulAction.orbitRel Gal(WitnessCycloField / ℚ) (Fin 3 → ℕ))
  obtain ⟨τ, hτ⟩ := exists_witness_nonid
  have hBC : qMk wVecB = qMk wVecC := by
    apply Quotient.sound
    refine ⟨τ, ?_⟩
    ext i
    change wVecC (witnessCompactification.rayAct τ⁻¹ i) = wVecB i
    have hτinv : τ⁻¹ ≠ 1 := inv_ne_one.mpr hτ
    change wVecC ((if τ⁻¹ = 1 then (1 : Equiv.Perm (Fin 3)) else Equiv.swap 0 1) i) = wVecB i
    simp only [hτinv, ↓reduceIte]
    fin_cases i <;> decide
  have hAB : qMk wVecA ≠ qMk wVecB := by
    intro heq
    have hrel := Quotient.exact heq
    obtain ⟨σ, hσ⟩ := hrel
    have h2 := congrFun hσ 2
    change wVecB (witnessCompactification.rayAct σ⁻¹ 2) = wVecA 2 at h2
    rw [witness_rayAct_two σ⁻¹] at h2
    exact absurd h2 (by decide)
  have himg : qMk '' {w : Fin 3 → ℕ | IsAllCriticalVec (fun _ : Fin 3 => 2) w} =
      (↑({qMk wVecA, qMk wVecB} : Finset _) : Set _) := by
    ext q
    simp only [Set.mem_image, Set.mem_ofPred_eq, witness_allCritical_iff, coe_insert,
      coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨w, rfl | rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr hBC.symm
    · rintro (rfl | rfl)
      · exact ⟨wVecA, Or.inl rfl, rfl⟩
      · exact ⟨wVecB, Or.inr (Or.inl rfl), rfl⟩
  change Nat.card (qMk '' {w : Fin 3 → ℕ | IsAllCriticalVec (fun _ : Fin 3 => 2) w}) = 2
  rw [himg, Nat.card_coe_set_eq, Set.ncard_coe_finset, card_pair hAB]

/-- **Explicit non-split multi-projective 3-fold satisfiability witness**
(`X = Res_{ℚ(ζ₃)/ℚ} ℙ^1_{ℚ(ζ₃)} × ℙ^1_ℚ ⊃ G ≅ 𝔾_{a, ℚ}^3` with uniform Campana weights
`m = (2, 2, 2)`, log-anticanonical polarization `λ = (3/2, 3/2, 3/2)`, `a = 1`, and finite bad-place
set `S = vectorBadPlaces ℚ ℚ(ζ₃)`):
formally verifies all hypotheses of `vector_group_quasi_campana_manin_power_saving`—including
finiteness and bad-place containment of `S` and `QuasiCampanaVectorSet` instances for all three
multiplicity regimes—while proving the exact strict three-way logarithmic exponent separation
`2 = rank Pic(X) < b_Campana = b_Darmon = 3 < b_weak = 4`. -/
theorem nonsplit_multiprojective_vector_jump_witness :
    ∃ (E R : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra ℚ E) (_ : IsGalois ℚ E)
      (_ : Fintype R) (_ : DecidableEq R) (_ : Nonempty R)
      (V : EquivariantVectorCompactification ℚ E R) (m : R → ℕ) (lam : R → ℝ)
      (S : Set (Place ℚ)),
      (∀ i : R, 1 ≤ m i) ∧
      (∀ (σ : Gal(E/ℚ)) (i : R), m (V.rayAct σ i) = m i) ∧
      IsAdjointRigidPolarization V m lam 1 ∧
      S.Finite ∧
      vectorBadPlaces ℚ E ≤ S ∧
      Nonempty (QuasiCampanaVectorSet V m (campanaVectorSet V m)) ∧
      Nonempty (QuasiCampanaVectorSet V m (darmonVectorSet V m)) ∧
      Nonempty (QuasiCampanaVectorSet V m (weakCampanaVectorSet m)) ∧
      totalVectorDim V = 3 ∧
      Module.finrank ℚ (VectorGroupPoint V) = 3 ∧
      vectorPicardRank V = 2 ∧
      moermanVectorLogExponent V m (campanaVectorSet V m) = 3 ∧
      moermanVectorLogExponent V m (darmonVectorSet V m) = 3 ∧
      moermanVectorLogExponent V m (weakCampanaVectorSet m) = 4 := by
  let m : Fin 3 → ℕ := fun _ => 2
  let lam : Fin 3 → ℝ := fun _ => (3 : ℝ) / 2
  let S : Set (Place ℚ) := vectorBadPlaces ℚ WitnessCycloField
  have hm_pos : ∀ i : Fin 3, 1 ≤ m i := fun _ => by decide
  have hm_gal : ∀ (σ : Gal(WitnessCycloField / ℚ)) (i : Fin 3),
      m (witnessCompactification.rayAct σ i) = m i := fun _ _ => rfl
  refine ⟨WitnessCycloField, Fin 3, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, witnessCompactification, m, lam, S,
    hm_pos, hm_gal, ?_, finite_vectorBadPlaces ℚ WitnessCycloField, le_rfl,
    ⟨quasiCampana_campanaVectorSet witnessCompactification hm_pos hm_gal⟩,
    ⟨quasiCampana_darmonVectorSet witnessCompactification hm_pos hm_gal⟩,
    ⟨quasiCampana_weakCampanaVectorSet witnessCompactification hm_pos hm_gal⟩,
    ?_, ?_, witness_picardRank, ?_, ?_, ?_⟩
  · refine ⟨by norm_num, fun _ => by norm_num, fun _ _ => rfl, fun i => ?_⟩
    unfold logAnticanonicalWeights witnessCompactification m lam
    norm_num
  · unfold totalVectorDim witnessCompactification
    decide
  · rw [finrank_vectorGroupPoint]
    unfold totalVectorDim witnessCompactification
    decide
  · rw [moermanVectorLogExponent_campana witnessCompactification hm_pos hm_gal,
      witness_picardRank, witness_singleOrbitCriticalOrbitCount]
  · rw [moermanVectorLogExponent_darmon witnessCompactification hm_pos hm_gal,
      witness_picardRank, witness_singleOrbitCriticalOrbitCount]
  · rw [moermanVectorLogExponent_weakCampana witnessCompactification hm_pos,
      witness_picardRank, witness_allCriticalOrbitCount]

end TruthMines.VectorGroupMPoints
