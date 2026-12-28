module

public import TruthMines.Results.LonelyRunnerCodimensionFour.SixTorusF5Certs

set_option autoImplicit false

/-!
# Projective `ℙ^1(𝔽_5)` Generator Structure of `2`-Subtori of `𝕋^6` Below `1 / 5`

Proves the `𝔽_5`-projective torsion structure theorem (`six_torus_below_fifth_generator_structure`)
for any proper no-free-coordinate `2`-dimensional subtorus `U ⊆ (ℝ/ℤ)^6` satisfying
`subtorusMaxLoneliness U < 1 / 5`:

1. `U` admits a saturated `2 × 6` integer generator matrix `u : Fin 2 → Fin 6 → ℤ` with an integer
   right inverse `R_u : Fin 6 → Fin 2 → ℤ` (`u · R_u = I_2`) such that
   `U = subtorusFromGenerators u`.
2. Every column of `u mod 5` is nonzero (ruling out `5`-divisible columns via the `5`-column
   `𝔽_5`-coloop codimension-`3` reduction, `lonely_runner_three_nat`, `lonely_runner_two_nat`,
   `exists_mod5_shift_scale_three_reals`, and the precompiled `ZMod 5` shift-scale certificates in
   `SixTorusF5Certs.lean`).
3. Every pair of distinct columns `j₁ ≠ j₂` of `u mod 5` has nonzero `2 × 2` determinant in
   `ZMod 5`, so the `6` columns of `u mod 5` biject onto the `6` lines of `ℙ^1(𝔽_5)`.
-/

@[expose] public section

namespace TruthMines.LonelyRunnerCodimensionFour

open scoped BigOperators
open TruthMines.LonelyRunnerSpectralGap
open TruthMines.LonelyRunnerCodimensionThree
open Module

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma fin4_eq_6 (x : Fin 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  fin_cases x <;> simp

private lemma fin5_eq_6 (x : Fin 5) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  fin_cases x <;> simp

private lemma fin6_eq_6 (x : Fin 6) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by
  fin_cases x <;> simp

/-! ### Section 1: Saturated `2 × 6` Generator Basis and `5`-Column `𝔽_5`-Coloop Reduction -/

private lemma fifth_le_distInt_mul_fifth_6 {m : ℕ} (hm1 : 1 ≤ m) (hm4 : m ≤ 4) :
    (1 : ℝ) / 5 ≤ distInt ((m : ℝ) * (1 / 5 : ℝ)) := by
  have h01 : ∀ {x : ℝ}, 0 ≤ x → x < 1 → distInt x = min x (1 - x) := by
    intro x h0 h1
    have hfl : ⌊x⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using h0, by simpa using h1⟩
    unfold distInt; rw [Int.fract, hfl]; simp
  interval_cases m <;>
    (push_cast; rw [h01 (by norm_num) (by norm_num)]; norm_num)

private lemma distInt_mul_int_eq_natAbs_6 (t : ℝ) (v : ℤ) :
    distInt (t * (v : ℝ)) = distInt (t * ((v.natAbs : ℕ) : ℝ)) := by
  rcases Int.natAbs_eq v with hv | hv
  · have hvR : (v : ℝ) = ((v.natAbs : ℕ) : ℝ) := by
      rw [← Int.cast_natCast]; exact congrArg Int.cast hv
    rw [hvR]
  · have hvR : (v : ℝ) = -((v.natAbs : ℕ) : ℝ) := by
      rw [← Int.cast_natCast, ← Int.cast_neg]; exact congrArg Int.cast hv
    rw [hvR]
    have : t * -((v.natAbs : ℕ) : ℝ) = -(t * ((v.natAbs : ℕ) : ℝ)) := by ring
    rw [this, distInt_neg]

private lemma distInt_zmod5_linear_shift_6 (θ₀ : Fin 2 → ℝ) (m : ℕ)
    (v z : Fin 2 → ℤ) (S : ZMod 5)
    (hmod : (((z 0 * v 0 + z 1 * v 1 : ℤ)) : ZMod 5) = S) :
    distInt (∑ r : Fin 2, ((m : ℝ) * θ₀ r + (z r : ℝ) / 5) * (v r : ℝ)) =
      distInt ((m : ℝ) * (∑ r : Fin 2, θ₀ r * (v r : ℝ)) + (S.val : ℝ) / 5) := by
  have hdvd : (5 : ℤ) ∣ ((z 0 * v 0 + z 1 * v 1) - (S.val : ℤ)) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
    rw [Int.cast_sub, hmod, Int.cast_natCast, ZMod.natCast_zmod_val, sub_self]
  rcases hdvd with ⟨kZ, hkZ⟩
  have hR : (z 0 : ℝ) * (v 0 : ℝ) + (z 1 : ℝ) * (v 1 : ℝ) =
      5 * (kZ : ℝ) + (S.val : ℝ) := by
    have : z 0 * v 0 + z 1 * v 1 = 5 * kZ + (S.val : ℤ) := by linarith
    exact_mod_cast this
  have hdec : (∑ r : Fin 2, ((m : ℝ) * θ₀ r + (z r : ℝ) / 5) * (v r : ℝ)) =
      ((m : ℝ) * (∑ r : Fin 2, θ₀ r * (v r : ℝ)) + (S.val : ℝ) / 5) + (kZ : ℝ) := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two]; linarith
  rw [hdec, distInt_add_int]

/-- Every proper `2`-dimensional subtorus `U ⊆ (ℝ/ℤ)^6` admits a saturated `2 × 6` integer
generator matrix `u` with an integer right inverse `R_u` (`u · R_u = I_2`) and no zero column. -/
private lemma saturated_generators_two_six {U : Set (Fin 6 → ℝ)}
    (hdim : IsSubtorusOfDim 2 6 U) (hprop : IsProperSubtorus U) :
    ∃ (u : Fin 2 → Fin 6 → ℤ) (R_u : Fin 6 → Fin 2 → ℤ),
      U = subtorusFromGenerators u ∧
      (∀ r s : Fin 2, (∑ j : Fin 6, u r j * R_u j s) = if r = s then 1 else 0) ∧
      (∀ j : Fin 6, ∃ r : Fin 2, u r j ≠ 0) := by
  rcases hdim with ⟨u₀, hli₀, rfl⟩
  let u₀R : Fin 2 → (Fin 6 → ℝ) := fun r j ↦ (u₀ r j : ℝ)
  let E : Submodule ℝ (Fin 6 → ℝ) := Submodule.span ℝ (Set.range u₀R)
  have hdimE : Module.finrank ℝ E = 2 := by
    simpa using finrank_span_eq_card hli₀
  let N : Submodule ℤ (Fin 6 → ℤ) :=
    { carrier := {z | (fun j ↦ (z j : ℝ)) ∈ E}
      add_mem' := fun {a b} ha hb ↦ by
        change (fun j ↦ ((a + b) j : ℝ)) ∈ E
        have : (fun j ↦ ((a + b) j : ℝ)) = (fun j ↦ (a j : ℝ)) + (fun j ↦ (b j : ℝ)) := by
          ext j; simp
        rw [this]; exact E.add_mem ha hb
      zero_mem' := by
        change (fun j : Fin 6 ↦ ((0 : Fin 6 → ℤ) j : ℝ)) ∈ E
        have : (fun j : Fin 6 ↦ ((0 : Fin 6 → ℤ) j : ℝ)) = 0 := by ext; simp
        rw [this]; exact E.zero_mem
      smul_mem' := fun c {a} ha ↦ by
        change (fun j ↦ ((c • a) j : ℝ)) ∈ E
        have : (fun j ↦ ((c • a) j : ℝ)) = (c : ℝ) • (fun j ↦ (a j : ℝ)) := by ext j; simp
        rw [this]; exact E.smul_mem (c : ℝ) ha }
  have hN_sat : IsSaturatedIntSubmodule N := by
    intro m z hm hmz
    have hR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    have hmem : (m : ℝ) • (fun j ↦ (z j : ℝ)) ∈ E := by
      have : (m : ℝ) • (fun j ↦ (z j : ℝ)) = (fun j ↦ ((m • z) j : ℝ)) := by ext j; simp
      rw [this]; exact hmz
    have := E.smul_mem (m : ℝ)⁻¹ hmem
    rwa [inv_smul_smul₀ hR] at this
  rcases exists_basis_of_saturated N hN_sat with ⟨k', hk'6, bM, hN_eq⟩
  let bMR := fieldBasisOfIntBasis ℝ bM
  let vR : Fin k' → (Fin 6 → ℝ) := fun r ↦ bMR (Fin.castLE hk'6 r)
  have hvR_li : LinearIndependent ℝ vR := bMR.linearIndependent.comp _ (Fin.castLE_injective hk'6)
  have hE_eq : E = Submodule.span ℝ (Set.range vR) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      have hur : u₀ r ∈ N := Submodule.subset_span ⟨r, rfl⟩
      rw [hN_eq] at hur
      refine Submodule.span_induction
        (p := fun z _ ↦ (fun j ↦ (z j : ℝ)) ∈ Submodule.span ℝ (Set.range vR))
        ?_ ?_ ?_ ?_ hur
      · rintro _ ⟨s, rfl⟩
        have : (fun j ↦ (bM (Fin.castLE hk'6 s) j : ℝ)) = vR s := by ext j; simp [vR, bMR]
        rw [this]; exact Submodule.subset_span ⟨s, rfl⟩
      · have : (fun j : Fin 6 ↦ ((0 : Fin 6 → ℤ) j : ℝ)) = 0 := by ext; simp
        rw [this]; exact Submodule.zero_mem _
      · intro a b _ _ ha hb
        have : (fun j ↦ ((a + b) j : ℝ)) = (fun j ↦ (a j : ℝ)) + (fun j ↦ (b j : ℝ)) := by
          ext j; simp
        rw [this]; exact Submodule.add_mem _ ha hb
      · intro c a _ ha
        have : (fun j ↦ ((c • a) j : ℝ)) = (c : ℝ) • (fun j ↦ (a j : ℝ)) := by ext j; simp
        rw [this]; exact Submodule.smul_mem _ (c : ℝ) ha
    · rw [Submodule.span_le]
      rintro _ ⟨s, rfl⟩
      have hbs : bM (Fin.castLE hk'6 s) ∈ N := by
        rw [hN_eq]; exact Submodule.subset_span ⟨s, rfl⟩
      have : vR s = (fun j ↦ (bM (Fin.castLE hk'6 s) j : ℝ)) := by ext j; simp [vR, bMR]
      rw [this]; exact hbs
  have hk2 : 2 = k' := by
    have hdim2 : Module.finrank ℝ E = k' := by
      rw [hE_eq]; simpa using finrank_span_eq_card hvR_li
    omega
  subst hk2
  let u : Fin 2 → Fin 6 → ℤ := fun r j ↦ bM (Fin.castLE hk'6 r) j
  let R_u : Fin 6 → Fin 2 → ℤ := fun j s ↦ bM.repr (Pi.single j 1) (Fin.castLE hk'6 s)
  have hU_eq : subtorusFromGenerators u₀ = subtorusFromGenerators u := by
    ext x
    constructor
    · rintro ⟨α, z, hx⟩
      have hmemE : (∑ r : Fin 2, α r • u₀R r) ∈ E :=
        Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
      rw [hE_eq, Submodule.mem_span_range_iff_exists_fun] at hmemE
      rcases hmemE with ⟨β, hβ⟩
      refine ⟨β, z, fun j ↦ ?_⟩
      rw [hx j]
      have hj := congrArg (fun f ↦ f j) hβ.symm
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, u₀R, vR, bMR,
        fieldBasisOfIntBasis_apply] at hj
      linarith
    · rintro ⟨β, z, hx⟩
      have hmemE : (∑ r : Fin 2, β r • vR r) ∈ Submodule.span ℝ (Set.range vR) :=
        Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
      rw [← hE_eq, Submodule.mem_span_range_iff_exists_fun] at hmemE
      rcases hmemE with ⟨α, hα⟩
      refine ⟨α, z, fun j ↦ ?_⟩
      rw [hx j]
      have hj := congrArg (fun f ↦ f j) hα.symm
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, u₀R, vR, bMR,
        fieldBasisOfIntBasis_apply] at hj
      linarith
  rcases int_basis_dual_identities bM with ⟨hAB, _⟩
  have hR_inv : ∀ r s : Fin 2, (∑ j : Fin 6, u r j * R_u j s) = if r = s then 1 else 0 := by
    intro r s
    have hZ := hAB (Fin.castLE hk'6 r) (Fin.castLE hk'6 s)
    have hmul : (∑ j : Fin 6, u r j * R_u j s) =
        ∑ j : Fin 6, bM.repr (Pi.single j 1) (Fin.castLE hk'6 s) * bM (Fin.castLE hk'6 r) j :=
      Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hmul, hZ]
    have hinj : Fin.castLE hk'6 r = Fin.castLE hk'6 s ↔ r = s :=
      ⟨fun h ↦ Fin.castLE_injective hk'6 h, fun h ↦ h ▸ rfl⟩
    simp [hinj]
  have hprop_u : IsProperSubtorus (subtorusFromGenerators u) := hU_eq ▸ hprop
  exact ⟨u, R_u, hU_eq, hR_inv, (isProperSubtorus_subtorusFromGenerators_iff u).mp hprop_u⟩

private lemma isGoodZ5_one_6 : isGoodZ5 1 = true := by decide

private lemma zmod5_hit_good_inv_6 (a q : ZMod 5) (ha : a ≠ 0) :
    ∃ t : ZMod 5, isGoodZ5 (a * t + q) = true := by
  refine ⟨a⁻¹ * (1 - q), ?_⟩
  rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul, sub_add_cancel]
  exact isGoodZ5_one_6

/-- **`5`-Column `𝔽_5`-Coloop Reduction**: if `u · R_u = I_2`, `subtorusFromGenerators u` has no
free coordinate and no zero column, and some `v : Fin 2 → ZMod 5` vanishes mod `5` on `5` columns
`j ≠ i₀` while `v · (u · i₀) ≠ 0` in `ZMod 5`, then some point of `subtorusFromGenerators u`
achieves simultaneous torus distance `≥ 1 / 5` on all `6` coordinates. -/
private lemma exists_fifth_point_of_five_on_f5_line
    (u : Fin 2 → Fin 6 → ℤ) (R_u : Fin 6 → Fin 2 → ℤ)
    (hR_inv : ∀ r s : Fin 2, (∑ j : Fin 6, u r j * R_u j s) = if r = s then 1 else 0)
    (hcol : ∀ j : Fin 6, ∃ r : Fin 2, u r j ≠ 0)
    (hnofree : ¬ HasFreeCoordinate (subtorusFromGenerators u))
    (i₀ : Fin 6) (v : Fin 2 → ZMod 5)
    (hv_i0 : v 0 * (u 0 i₀ : ZMod 5) + v 1 * (u 1 i₀ : ZMod 5) ≠ 0)
    (hv_rest : ∀ j : Fin 6, j ≠ i₀ → v 0 * (u 0 j : ZMod 5) + v 1 * (u 1 j : ZMod 5) = 0) :
    ∃ x ∈ subtorusFromGenerators u, ∀ j : Fin 6, (1 : ℝ) / 5 ≤ distInt (x j) := by
  let u_del : Fin 2 → Fin 5 → ℤ := fun r i ↦ u r (i₀.succAbove i)
  have hli_del : LinearIndependent ℝ (fun r : Fin 2 ↦ fun i : Fin 5 ↦ (u_del r i : ℝ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hrest : ∀ j : Fin 6, j ≠ i₀ → (∑ r : Fin 2, c r * (u r j : ℝ)) = 0 := by
      intro j hj
      rcases Fin.exists_succAbove_eq hj with ⟨i, rfl⟩
      have hi := congrArg (fun f ↦ f i) hc
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, u_del] using hi
    let t₀ : ℝ := ∑ r : Fin 2, c r * (u r i₀ : ℝ)
    by_cases ht₀ : t₀ ≠ 0
    · exfalso
      apply hnofree
      refine ⟨i₀, fun x ⟨αx, zx, hx⟩ t ↦ ?_⟩
      let δ : ℝ := t - x i₀
      refine ⟨fun r ↦ αx r + (δ / t₀) * c r, zx, fun j ↦ ?_⟩
      by_cases hji : j = i₀
      · subst hji
        rw [Function.update_self]
        have hsum : (∑ r : Fin 2, (αx r + (δ / t₀) * c r) * (u r j : ℝ)) =
            (∑ r : Fin 2, αx r * (u r j : ℝ)) + (δ / t₀) * t₀ := by
          dsimp [t₀]; simp [Fin.sum_univ_two]; ring
        rw [hsum, div_mul_cancel₀ _ ht₀]
        dsimp [δ]; linarith [hx j]
      · rw [Function.update_of_ne hji, hx j]
        have hz0 := hrest j hji
        have hsum : (∑ r : Fin 2, (αx r + (δ / t₀) * c r) * (u r j : ℝ)) =
            (∑ r : Fin 2, αx r * (u r j : ℝ)) + (δ / t₀) * (∑ r : Fin 2, c r * (u r j : ℝ)) := by
          simp [Fin.sum_univ_two]; ring
        rw [hsum, hz0, mul_zero, add_zero]
    · push Not at ht₀
      have hall : ∀ j : Fin 6, (∑ r : Fin 2, c r * (u r j : ℝ)) = 0 := by
        intro j
        by_cases hji : j = i₀
        · subst hji; exact ht₀
        · exact hrest j hji
      intro s
      have hid : ∀ r : Fin 2,
          (∑ j : Fin 6, (u r j : ℝ) * (R_u j s : ℝ)) = if r = s then 1 else 0 := by
        intro r
        have hZ := congrArg (fun z : ℤ ↦ (z : ℝ)) (hR_inv r s)
        push_cast at hZ
        simpa using hZ
      calc
        c s = ∑ r : Fin 2, c r * (if r = s then (1 : ℝ) else 0) := by simp
        _ = ∑ r : Fin 2, c r * (∑ j : Fin 6, (u r j : ℝ) * (R_u j s : ℝ)) := by simp_rw [hid]
        _ = ∑ j : Fin 6, (∑ r : Fin 2, c r * (u r j : ℝ)) * (R_u j s : ℝ) := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ by ring
        _ = 0 := by simp_rw [hall, zero_mul, Finset.sum_const_zero]
  have hdim_del : IsSubtorusOfDim 2 5 (subtorusFromGenerators u_del) := ⟨u_del, hli_del, rfl⟩
  have hprop_del : IsProperSubtorus (subtorusFromGenerators u_del) :=
    (isProperSubtorus_subtorusFromGenerators_iff u_del).mpr fun i ↦ hcol (i₀.succAbove i)
  have hml_del :=
    (codim_le_three_loneliness_ge_fifth (by omega : 0 < 5) (by omega : 5 ≤ 2 + 3)
      hdim_del hprop_del).1
  rcases (le_subtorusMaxLoneliness_iff_exists (by omega : 0 < 5) hdim_del).mp hml_del with
    ⟨x_del, ⟨θ₀, z_del, hx_del⟩, hdist_del⟩
  let α_i0 : ℝ := ∑ r : Fin 2, θ₀ r * (u r i₀ : ℝ)
  rcases zmod5_hit_good_inv_6 (v 0 * (u 0 i₀ : ZMod 5) + v 1 * (u 1 i₀ : ZMod 5))
      (qMod5_6 α_i0) hv_i0 with ⟨t5, hg_i0⟩
  let z : Fin 2 → ℤ := ![((v 0 * t5).val : ℤ), ((v 1 * t5).val : ℤ)]
  let θ : Fin 2 → ℝ := fun r ↦ ((1 : ℕ) : ℝ) * θ₀ r + (z r : ℝ) / 5
  refine ⟨fun j ↦ ∑ r : Fin 2, θ r * (u r j : ℝ), ⟨θ, 0, fun j ↦ by simp⟩, fun j ↦ ?_⟩
  by_cases hji : j = i₀
  · subst hji
    let S : ZMod 5 := (v 0 * (u 0 j : ZMod 5) + v 1 * (u 1 j : ZMod 5)) * t5
    have hmod : (((z 0 * u 0 j + z 1 * u 1 j : ℤ)) : ZMod 5) = S := by
      dsimp [z, S]; push_cast; simp; ring
    rw [distInt_zmod5_linear_shift_6 θ₀ 1 (fun r ↦ u r j) z S hmod]
    have h1mul : ((1 : ℕ) : ℝ) * (∑ r : Fin 2, θ₀ r * (u r j : ℝ)) = α_i0 := by
      dsimp [α_i0]; push_cast; ring
    rw [h1mul]
    exact fifth_le_distInt_of_isGoodZ5 α_i0 S (by simpa [S, add_mul, mul_assoc] using hg_i0)
  · rcases Fin.exists_succAbove_eq hji with ⟨i, rfl⟩
    have hmod : (((z 0 * u 0 (i₀.succAbove i) + z 1 * u 1 (i₀.succAbove i) : ℤ)) : ZMod 5) = 0 := by
      dsimp [z]; push_cast; simp
      calc
        v 0 * t5 * (u 0 (i₀.succAbove i) : ZMod 5) + v 1 * t5 * (u 1 (i₀.succAbove i) : ZMod 5)
          = (v 0 * (u 0 (i₀.succAbove i) : ZMod 5) + v 1 * (u 1 (i₀.succAbove i) : ZMod 5)) * t5 := by
            ring
        _ = 0 := by rw [hv_rest _ hji, zero_mul]
    rw [distInt_zmod5_linear_shift_6 θ₀ 1 (fun r ↦ u r (i₀.succAbove i)) z 0 hmod]
    have h0val : ((0 : ZMod 5).val : ℝ) / 5 = 0 := by dsimp [ZMod.val]; norm_num
    have h1mul : ((1 : ℕ) : ℝ) * (∑ r : Fin 2, θ₀ r * (u r (i₀.succAbove i) : ℝ)) + 0 =
        x_del i - (z_del i : ℝ) := by
      rw [hx_del i]; dsimp [u_del]; push_cast; ring
    rw [h0val, h1mul, sub_eq_add_neg, ← Int.cast_neg, distInt_add_int]
    exact hdist_del i

/-! ### Section 2: `ZMod 5` Bridges for `s_cnt = 2` (`4` Columns) and `s_cnt = 1` (`5` Columns) -/

private lemma det5Nat_eq_val (a b c d : ZMod 5) :
    (a.val * d.val + (5 - (b.val * c.val) % 5)) % 5 = (a * d - b * c).val := by
  have hbc_lt : (b.val * c.val) % 5 < 5 := Nat.mod_lt _ (by omega)
  have hc1 : (((a.val * d.val + (5 - (b.val * c.val) % 5) : ℕ)) : ZMod 5) = a * d - b * c := by
    have hsub : (((5 - (b.val * c.val) % 5 : ℕ)) : ZMod 5) = -(b * c) := by
      rw [Nat.cast_sub (le_of_lt hbc_lt)]
      have hmod : ((((b.val * c.val) % 5 : ℕ)) : ZMod 5) = b * c := by
        rw [ZMod.natCast_mod]; push_cast; simp
      have h50 : ((5 : ℕ) : ZMod 5) = 0 := rfl
      rw [h50, hmod, zero_sub]
    push_cast; rw [hsub]; simp; ring
  rw [← hc1, ZMod.val_natCast]

private lemma onLineNat6_iff_zmod5 (a b c d : ZMod 5) :
    onLineNat6 (a.val, b.val) (c.val, d.val) = decide (a * d - b * c = 0) := by
  unfold onLineNat6
  dsimp only
  rw [det5Nat_eq_val]
  by_cases h : a * d - b * c = 0
  · rw [h]; rfl
  · simp only [h, decide_false]
    exact beq_false_of_ne fun h0 ↦ h (zmod5_eq_zero_of_val h0)

private lemma det5Nat_zero_iff (u0 u1 v0 v1 : ZMod 5) :
    ((u0.val * v1.val + (5 - (u1.val * v0.val) % 5)) % 5 == 0) =
      decide (u0 * v1 - u1 * v0 = 0) :=
  onLineNat6_iff_zmod5 u0 u1 v0 v1

private lemma inv5Nat6_cast_eq_inv (d : ZMod 5) (hd : d ≠ 0) :
    ((inv5Nat6 d.val : ℕ) : ZMod 5) = d⁻¹ := by
  apply mul_left_cancel₀ hd
  rw [mul_inv_cancel₀ hd]
  have hlt : d.val < 5 := ZMod.val_lt d
  have hmul : (d.val * inv5Nat6 d.val) % 5 = 1 := by
    by_cases h0 : d.val = 0
    · exact False.elim (hd (zmod5_eq_zero_of_val h0))
    · interval_cases d.val <;> first | contradiction | rfl
  have hc : (((d.val * inv5Nat6 d.val : ℕ)) : ZMod 5) = d * ((inv5Nat6 d.val : ℕ) : ZMod 5) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [← hc, ← ZMod.natCast_mod, hmul, Nat.cast_one]

private lemma neg_val_nat_cast_z5 (x : ZMod 5) :
    (((5 - x.val % 5 : ℕ)) : ZMod 5) = -x := by
  have hlt : x.val < 5 := ZMod.val_lt x
  rw [Nat.mod_eq_of_lt hlt, Nat.cast_sub (le_of_lt hlt)]
  have h50 : ((5 : ℕ) : ZMod 5) = 0 := rfl
  rw [h50, ZMod.natCast_zmod_val, zero_sub]

private lemma inv2x2_coeff_eq_zmod5 (u0 u1 v0 v1 : ZMod 5)
    (hdet : u0 * v1 - u1 * v0 ≠ 0) :
    let dNat := (u0.val * v1.val + (5 - (u1.val * v0.val) % 5)) % 5
    let idet := inv5Nat6 dNat
    let dZ := u0 * v1 - u1 * v0
    (v1.val * idet) % 5 = (v1 * dZ⁻¹).val ∧
    (((5 - v0.val % 5) * idet) % 5) = (-v0 * dZ⁻¹).val ∧
    (((5 - u1.val % 5) * idet) % 5) = (-u1 * dZ⁻¹).val ∧
    (u0.val * idet) % 5 = (u0 * dZ⁻¹).val := by
  dsimp only
  rw [det5Nat_eq_val u0 u1 v0 v1]
  set dZ := u0 * v1 - u1 * v0
  have hid : ((inv5Nat6 dZ.val : ℕ) : ZMod 5) = dZ⁻¹ := inv5Nat6_cast_eq_inv dZ hdet
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hc : (((v1.val * inv5Nat6 dZ.val : ℕ)) : ZMod 5) = v1 * dZ⁻¹ := by
      push_cast; rw [ZMod.natCast_zmod_val, hid]
    rw [← hc, ZMod.val_natCast]
  · have hc : ((((5 - v0.val % 5) * inv5Nat6 dZ.val : ℕ)) : ZMod 5) = -v0 * dZ⁻¹ := by
      push_cast; rw [neg_val_nat_cast_z5, hid]
    rw [← hc, ZMod.val_natCast]
  · have hc : ((((5 - u1.val % 5) * inv5Nat6 dZ.val : ℕ)) : ZMod 5) = -u1 * dZ⁻¹ := by
      push_cast; rw [neg_val_nat_cast_z5, hid]
    rw [← hc, ZMod.val_natCast]
  · have hc : (((u0.val * inv5Nat6 dZ.val : ℕ)) : ZMod 5) = u0 * dZ⁻¹ := by
      push_cast; rw [ZMod.natCast_zmod_val, hid]
    rw [← hc, ZMod.val_natCast]

private def half12Z5 (i : ℕ) : ZMod 5 × ZMod 5 :=
  (((half12Arr6 i).1 : ZMod 5), ((half12Arr6 i).2 : ZMod 5))

private def line6Z5 (i : ℕ) : ZMod 5 × ZMod 5 :=
  (((line6Arr6 i).1 : ZMod 5), ((line6Arr6 i).2 : ZMod 5))

private lemma half12Z5_val {i : ℕ} (hi : i < 12) :
    ((half12Z5 i).1.val, (half12Z5 i).2.val) = half12Arr6 i := by
  interval_cases i <;> rfl

private lemma line6Z5_val {i : ℕ} (hi : i < 6) :
    ((line6Z5 i).1.val, (line6Z5 i).2.val) = line6Arr6 i := by
  interval_cases i <;> rfl

private lemma line6Z5_nz {i : ℕ} (hi : i < 6) :
    (line6Z5 i).1 ≠ 0 ∨ (line6Z5 i).2 ≠ 0 := by
  interval_cases i <;> decide

private lemma exists_half12_of_nz (a b : ZMod 5) (h : a ≠ 0 ∨ b ≠ 0) :
    ∃ (i : ℕ) (s : ZMod 5), i < 12 ∧ (s = 1 ∨ s = -1) ∧
      a = s * (half12Z5 i).1 ∧ b = s * (half12Z5 i).2 := by
  have hall : ([0, 1, 2, 3, 4].all fun x ↦ [0, 1, 2, 3, 4].all fun y ↦
      if x == 0 && y == 0 then true else
      (List.range 12).any fun i ↦ [1, 4].any fun s ↦
        x == (s * (half12Arr6 i).1) % 5 && y == (s * (half12Arr6 i).2) % 5) = true := by decide
  have hm : ∀ z : ZMod 5, z.val ∈ ([0, 1, 2, 3, 4] : List ℕ) := by
    intro z; have := ZMod.val_lt z; interval_cases z.val <;> simp
  rw [List.all_eq_true] at hall; have h1 := hall a.val (hm a)
  rw [List.all_eq_true] at h1; have h2 := h1 b.val (hm b)
  have hcond : (a.val == 0 && b.val == 0) = false := by
    rw [Bool.and_eq_false_iff]
    rcases h with ha | hb
    · exact Or.inl (beq_false_of_ne fun h0 ↦ ha (zmod5_eq_zero_of_val h0))
    · exact Or.inr (beq_false_of_ne fun h0 ↦ hb (zmod5_eq_zero_of_val h0))
  simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h2
  rw [List.any_eq_true] at h2
  rcases h2 with ⟨i, hi_mem, hi⟩
  have hi_lt : i < 12 := List.mem_range.mp hi_mem
  rw [List.any_eq_true] at hi
  rcases hi with ⟨sn, hsn_mem, heq⟩
  rw [Bool.and_eq_true] at heq
  let s : ZMod 5 := (sn : ZMod 5)
  have hs_pm : s = 1 ∨ s = -1 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsn_mem
    rcases hsn_mem with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (by decide)
  refine ⟨i, s, hi_lt, hs_pm, ?_, ?_⟩
  · have hc : (((sn * (half12Arr6 i).1 : ℕ)) : ZMod 5) = s * (half12Z5 i).1 := by
      dsimp [s, half12Z5]; push_cast; rfl
    rw [← hc, ← ZMod.natCast_mod, ← eq_of_beq heq.1, ZMod.natCast_zmod_val]
  · have hc : (((sn * (half12Arr6 i).2 : ℕ)) : ZMod 5) = s * (half12Z5 i).2 := by
      dsimp [s, half12Z5]; push_cast; rfl
    rw [← hc, ← ZMod.natCast_mod, ← eq_of_beq heq.2, ZMod.natCast_zmod_val]

private lemma exists_line6_of_nz (a b : ZMod 5) (h : a ≠ 0 ∨ b ≠ 0) :
    ∃ (il : ℕ) (c : ZMod 5), il < 6 ∧ c ≠ 0 ∧
      a = c * (line6Z5 il).1 ∧ b = c * (line6Z5 il).2 := by
  have hall : ([0, 1, 2, 3, 4].all fun x ↦ [0, 1, 2, 3, 4].all fun y ↦
      if x == 0 && y == 0 then true else
      (List.range 6).any fun il ↦ [1, 2, 3, 4].any fun c ↦
        x == (c * (line6Arr6 il).1) % 5 && y == (c * (line6Arr6 il).2) % 5) = true := by decide
  have hm : ∀ z : ZMod 5, z.val ∈ ([0, 1, 2, 3, 4] : List ℕ) := by
    intro z; have := ZMod.val_lt z; interval_cases z.val <;> simp
  rw [List.all_eq_true] at hall; have h1 := hall a.val (hm a)
  rw [List.all_eq_true] at h1; have h2 := h1 b.val (hm b)
  have hcond : (a.val == 0 && b.val == 0) = false := by
    rw [Bool.and_eq_false_iff]
    rcases h with ha | hb
    · exact Or.inl (beq_false_of_ne fun h0 ↦ ha (zmod5_eq_zero_of_val h0))
    · exact Or.inr (beq_false_of_ne fun h0 ↦ hb (zmod5_eq_zero_of_val h0))
  simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h2
  rw [List.any_eq_true] at h2
  rcases h2 with ⟨il, hil_mem, hil⟩
  have hil_lt : il < 6 := List.mem_range.mp hil_mem
  rw [List.any_eq_true] at hil
  rcases hil with ⟨cn, hcn_mem, heq⟩
  rw [Bool.and_eq_true] at heq
  let c : ZMod 5 := (cn : ZMod 5)
  have hc_nz : c ≠ 0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcn_mem
    rcases hcn_mem with rfl | rfl | rfl | rfl <;> decide
  refine ⟨il, c, hil_lt, hc_nz, ?_, ?_⟩
  · have hc : (((cn * (line6Arr6 il).1 : ℕ)) : ZMod 5) = c * (line6Z5 il).1 := by
      dsimp [c, line6Z5]; push_cast; rfl
    rw [← hc, ← ZMod.natCast_mod, ← eq_of_beq heq.1, ZMod.natCast_zmod_val]
  · have hc : (((cn * (line6Arr6 il).2 : ℕ)) : ZMod 5) = c * (line6Z5 il).2 := by
      dsimp [c, line6Z5]; push_cast; rfl
    rw [← hc, ← ZMod.natCast_mod, ← eq_of_beq heq.2, ZMod.natCast_zmod_val]

private lemma sort3_indices_6 (f : Fin 3 → ℕ) :
    ∃ σ : Equiv.Perm (Fin 3), f (σ 0) ≤ f (σ 1) ∧ f (σ 1) ≤ f (σ 2) := by
  by_cases h01 : f 0 ≤ f 1
  · by_cases h12 : f 1 ≤ f 2
    · exact ⟨perm3Equiv6 0, by change f 0 ≤ f 1 ∧ f 1 ≤ f 2; exact ⟨h01, h12⟩⟩
    · by_cases h02 : f 0 ≤ f 2
      · exact ⟨perm3Equiv6 1, by change f 0 ≤ f 2 ∧ f 2 ≤ f 1; omega⟩
      · exact ⟨perm3Equiv6 4, by change f 2 ≤ f 0 ∧ f 0 ≤ f 1; omega⟩
  · by_cases h02 : f 0 ≤ f 2
    · exact ⟨perm3Equiv6 2, by change f 1 ≤ f 0 ∧ f 0 ≤ f 2; omega⟩
    · by_cases h12 : f 1 ≤ f 2
      · exact ⟨perm3Equiv6 3, by change f 1 ≤ f 2 ∧ f 2 ≤ f 0; omega⟩
      · exact ⟨perm3Equiv6 5, by change f 2 ≤ f 1 ∧ f 1 ≤ f 0; omega⟩

private lemma exists_verifyWord6_of_walk :
    ∀ (ts : List (ℕ × ℕ × ℕ)) (ps : List ℕ),
      walkTriples6 ts ps = true →
      ∀ t ∈ ts, ∀ {il : ℕ}, il < 6 →
        ∃ w : ℕ, verifyWord6 (half12Arr6 t.1) (half12Arr6 t.2.1) (half12Arr6 t.2.2)
          (line6Arr6 il) w = true
  | [], [], _, _, ht, _, _ => False.elim (List.not_mem_nil ht)
  | [], _ :: _, h, _, _, _, _ => by cases h
  | _ :: _, [], h, _, _, _, _ => by cases h
  | _ :: _, [_], h, _, _, _, _ => by cases h
  | (_, _, _) :: ts, p0 :: p1 :: ps, h, t, ht, il, hil => by
      unfold walkTriples6 at h
      simp only [Bool.and_eq_true] at h
      rcases h with ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, hrest⟩
      rcases List.mem_cons.mp ht with rfl | hmem
      · interval_cases il
        · exact ⟨_, h0⟩
        · exact ⟨_, h1⟩
        · exact ⟨_, h2⟩
        · exact ⟨_, h3⟩
        · exact ⟨_, h4⟩
        · exact ⟨_, h5⟩
      · exact exists_verifyWord6_of_walk ts ps hrest t hmem hil

private lemma exists_verifyWord6_of_sorted {i2 i3 i4 il : ℕ}
    (h23 : i2 ≤ i3) (h34 : i3 ≤ i4) (h4 : i4 < 12) (hil : il < 6) :
    ∃ w : ℕ, verifyWord6 (half12Arr6 i2) (half12Arr6 i3) (half12Arr6 i4)
      (line6Arr6 il) w = true := by
  have hmem : (i2, i3, i4) ∈ sortedTriples12 := by
    dsimp [sortedTriples12]
    rw [List.mem_flatMap]
    refine ⟨i2, List.mem_range.mpr (by omega), ?_⟩
    rw [List.mem_flatMap]
    refine ⟨i3, List.mem_range.mpr (by omega), ?_⟩
    have hnot1 : ¬ (i3 < i2) := by omega
    simp only [hnot1, ↓reduceIte, List.mem_flatMap]
    refine ⟨i4, List.mem_range.mpr h4, ?_⟩
    have hnot2 : ¬ (i4 < i3) := by omega
    simp [hnot2]
  have hsplit : sortedTriples12 =
      sortedTriples12.take 91 ++
      ((sortedTriples12.drop 91).take 91 ++
      ((sortedTriples12.drop 182).take 91 ++ sortedTriples12.drop 273)) := by
    have e3 : (sortedTriples12.drop 182).take 91 ++ sortedTriples12.drop 273 =
        sortedTriples12.drop 182 := by
      have : sortedTriples12.drop 273 = (sortedTriples12.drop 182).drop 91 := by
        rw [List.drop_drop]
      rw [this, List.take_append_drop]
    have e2 : (sortedTriples12.drop 91).take 91 ++ sortedTriples12.drop 182 =
        sortedTriples12.drop 91 := by
      have : sortedTriples12.drop 182 = (sortedTriples12.drop 91).drop 91 := by
        rw [List.drop_drop]
      rw [this, List.take_append_drop]
    rw [e3, e2, List.take_append_drop]
  rw [hsplit] at hmem
  rcases List.mem_append.mp hmem with hm0 | hm
  · exact exists_verifyWord6_of_walk _ _ s1Cert0_ok _ hm0 hil
  · rcases List.mem_append.mp hm with hm1 | hm
    · exact exists_verifyWord6_of_walk _ _ s1Cert1_ok _ hm1 hil
    · rcases List.mem_append.mp hm with hm2 | hm3
      · exact exists_verifyWord6_of_walk _ _ s1Cert2_ok _ hm2 hil
      · exact exists_verifyWord6_of_walk _ _ s1Cert3_ok _ hm3 hil

private def basisPairFun5 (b : ℕ) (x : Fin 5) : Fin 5 :=
  let (i0, i1, k0, k1, k2) := basisPairArr6 b
  match x.1 with
  | 0 => ⟨i0 % 5, Nat.mod_lt _ (by omega)⟩
  | 1 => ⟨i1 % 5, Nat.mod_lt _ (by omega)⟩
  | 2 => ⟨k0 % 5, Nat.mod_lt _ (by omega)⟩
  | 3 => ⟨k1 % 5, Nat.mod_lt _ (by omega)⟩
  | _ => ⟨k2 % 5, Nat.mod_lt _ (by omega)⟩

private lemma basisPairFun5_bijective {b : ℕ} (hb : b < 20) :
    Function.Bijective (basisPairFun5 b) := by
  have hsurj : Function.Surjective (basisPairFun5 b) := by
    interval_cases b <;> decide
  exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩

private noncomputable def basisPairEquiv5 {b : ℕ} (hb : b < 20) : Equiv.Perm (Fin 5) :=
  Equiv.ofBijective (basisPairFun5 b) (basisPairFun5_bijective hb)

private lemma basisPairEquiv5_vals {b : ℕ} (hb : b < 20) :
    ((basisPairEquiv5 hb 0).val, (basisPairEquiv5 hb 1).val, (basisPairEquiv5 hb 2).val,
     (basisPairEquiv5 hb 3).val, (basisPairEquiv5 hb 4).val) = basisPairArr6 b := by
  change ((basisPairFun5 b 0).val, (basisPairFun5 b 1).val, (basisPairFun5 b 2).val,
    (basisPairFun5 b 3).val, (basisPairFun5 b 4).val) = basisPairArr6 b
  interval_cases b <;> rfl

private def mkCanonM5 (i2 i3 i4 : ℕ) (r : Fin 2) (j : Fin 5) : ZMod 5 :=
  match j.1 with
  | 0 => if r = 0 then 1 else 0
  | 1 => if r = 0 then 0 else 1
  | 2 => if r = 0 then (half12Z5 i2).1 else (half12Z5 i2).2
  | 3 => if r = 0 then (half12Z5 i3).1 else (half12Z5 i3).2
  | _ => if r = 0 then (half12Z5 i4).1 else (half12Z5 i4).2

private def mkCanonL0 (il : ℕ) (r : Fin 2) : ZMod 5 :=
  if r = 0 then (line6Z5 il).1 else (line6Z5 il).2

private lemma verifyWord6_sound {i2 i3 i4 il w : ℕ}
    (hi2 : i2 < 12) (hi3 : i3 < 12) (hi4 : i4 < 12) (hil : il < 6)
    (hok : verifyWord6 (half12Arr6 i2) (half12Arr6 i3) (half12Arr6 i4) (line6Arr6 il) w = true) :
    (∃ (v : Fin 2 → ZMod 5) (i_star : Fin 5),
      (v 0 ≠ 0 ∨ v 1 ≠ 0) ∧
      ∀ j : Fin 5, j ≠ i_star →
        v 0 * mkCanonM5 i2 i3 i4 0 j + v 1 * mkCanonM5 i2 i3 i4 1 j = 0) ∨
    (∃ (e_b : Equiv.Perm (Fin 5)) (R : Fin 3 → Fin 2 → ZMod 5),
      mkCanonM5 i2 i3 i4 0 (e_b 0) * mkCanonM5 i2 i3 i4 1 (e_b 1) -
        mkCanonM5 i2 i3 i4 1 (e_b 0) * mkCanonM5 i2 i3 i4 0 (e_b 1) ≠ 0 ∧
      mkCanonM5 i2 i3 i4 0 (e_b 1) * mkCanonL0 il 1 -
        mkCanonM5 i2 i3 i4 1 (e_b 1) * mkCanonL0 il 0 ≠ 0 ∧
      (∀ t : Fin 3, ∀ r : Fin 2,
        mkCanonM5 i2 i3 i4 r (e_b ⟨t.1 + 2, by omega⟩) =
          R t 0 * mkCanonM5 i2 i3 i4 r (e_b 0) + R t 1 * mkCanonM5 i2 i3 i4 r (e_b 1)) ∧
      HasShiftScale3x2 R) := by
  let M0 := mkCanonM5 i2 i3 i4
  let l0 := mkCanonL0 il
  have hM0_val : ∀ j : Fin 5,
      ((M0 0 j).val, (M0 1 j).val) =
        getColNat6 (half12Arr6 i2) (half12Arr6 i3) (half12Arr6 i4) j.1 := by
    intro j
    fin_cases j
    · rfl
    · rfl
    · simpa [M0, mkCanonM5, getColNat6] using half12Z5_val hi2
    · simpa [M0, mkCanonM5, getColNat6] using half12Z5_val hi3
    · simpa [M0, mkCanonM5, getColNat6] using half12Z5_val hi4
  have hl0_val : ((l0 0).val, (l0 1).val) = line6Arr6 il := by
    simpa [l0, mkCanonL0] using line6Z5_val hil
  unfold verifyWord6 at hok
  set kind := w % 64
  by_cases hkind5 : Nat.ble kind 5 = true
  · rw [ite_eq_left hkind5] at hok
    simp only [Bool.and_eq_true] at hok
    rcases hok with ⟨hist_le, hall⟩
    have hkind_lt : kind < 6 := by have := Nat.le_of_ble_eq_true hkind5; omega
    have hist_lt : w / 64 < 5 := by have := Nat.le_of_ble_eq_true hist_le; omega
    let ln := line6Z5 kind
    let v : Fin 2 → ZMod 5 := ![ln.2, -ln.1]
    have hv_nz : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      rcases line6Z5_nz hkind_lt with h1 | h2
      · exact Or.inr (neg_ne_zero.mpr h1)
      · exact Or.inl h2
    refine Or.inl ⟨v, ⟨w / 64, hist_lt⟩, hv_nz, fun j hj ↦ ?_⟩
    rw [List.all_eq_true] at hall
    have hj_mem : j.1 ∈ ([0, 1, 2, 3, 4] : List ℕ) := by fin_cases j <;> simp
    have hj_ok := hall j.1 hj_mem
    have hj_neq : (j.1 == w / 64) = false :=
      beq_false_of_ne fun heq ↦ hj (Fin.ext heq)
    simp only [hj_neq, Bool.false_or] at hj_ok
    rw [← hM0_val j, ← line6Z5_val hkind_lt, onLineNat6_iff_zmod5, decide_eq_true_eq] at hj_ok
    dsimp [v, ln]; rw [sub_eq_zero] at hj_ok; linear_combination hj_ok
  · rw [ite_eq_right hkind5] at hok
    set w1 := w / 64
    set b_idx := w1 % 32
    set w2 := w1 / 32
    set p_idx := w2 % 8
    set w3 := w2 / 8
    set emask := w3 % 8
    set w4 := w3 / 8
    set s0n := if w4 % 2 == 0 then 1 else 4
    set c1n := (w4 / 2) + 1
    by_cases hguard : (!Nat.ble b_idx 19 || !Nat.ble p_idx 5 || !Nat.ble c1n 4) = true
    · rw [ite_eq_left hguard] at hok; cases hok
    · rw [ite_eq_right hguard] at hok
      have hguardF := Bool.eq_false_iff.mpr hguard
      rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false',
          Bool.not_eq_false', Bool.not_eq_false'] at hguardF
      have hb_lt : b_idx < 20 := by have := Nat.le_of_ble_eq_true hguardF.1.1; omega
      have hp_lt : p_idx < 6 := by have := Nat.le_of_ble_eq_true hguardF.1.2; omega
      have hc1_le : c1n ≤ 4 := Nat.le_of_ble_eq_true hguardF.2
      have hc1_ge : 1 ≤ c1n := by dsimp [c1n]; omega
      let e_b : Equiv.Perm (Fin 5) := basisPairEquiv5 hb_lt
      have heb_vals := basisPairEquiv5_vals hb_lt
      rw [← heb_vals] at hok
      dsimp only at hok
      rw [← hM0_val (e_b 0), ← hM0_val (e_b 1), ← hM0_val (e_b 2),
          ← hM0_val (e_b 3), ← hM0_val (e_b 4), ← hl0_val] at hok
      by_cases honl : onLineNat6 ((M0 0 (e_b 1)).val, (M0 1 (e_b 1)).val)
          ((l0 0).val, (l0 1).val) = true
      · rw [ite_eq_left honl] at hok; cases hok
      · rw [ite_eq_right honl] at hok
        have hnot_onl : M0 0 (e_b 1) * l0 1 - M0 1 (e_b 1) * l0 0 ≠ 0 := by
          have honlF := Bool.eq_false_iff.mpr honl
          rw [onLineNat6_iff_zmod5] at honlF
          exact of_decide_eq_false honlF
        set detNat := ((M0 0 (e_b 0)).val * (M0 1 (e_b 1)).val +
            (5 - ((M0 1 (e_b 0)).val * (M0 0 (e_b 1)).val) % 5)) % 5
        by_cases hdet0 : (detNat == 0) = true
        · rw [ite_eq_left hdet0] at hok; cases hok
        · rw [ite_eq_right hdet0] at hok
          have hdetZ : M0 0 (e_b 0) * M0 1 (e_b 1) - M0 1 (e_b 0) * M0 0 (e_b 1) ≠ 0 := by
            have hdet0F := Bool.eq_false_iff.mpr hdet0
            have hiff := det5Nat_zero_iff (M0 0 (e_b 0)) (M0 1 (e_b 0)) (M0 0 (e_b 1)) (M0 1 (e_b 1))
            dsimp [detNat] at hdet0F
            rw [hiff] at hdet0F
            exact of_decide_eq_false hdet0F
          let dZ : ZMod 5 := M0 0 (e_b 0) * M0 1 (e_b 1) - M0 1 (e_b 0) * M0 0 (e_b 1)
          let R : Fin 3 → Fin 2 → ZMod 5 := fun t c ↦
            let kt : Fin 5 := e_b ⟨t.1 + 2, by omega⟩
            if c = 0 then (M0 1 (e_b 1) * M0 0 kt - M0 0 (e_b 1) * M0 1 kt) * dZ⁻¹
            else (-M0 1 (e_b 0) * M0 0 kt + M0 0 (e_b 0) * M0 1 kt) * dZ⁻¹
          have hR0 : ∀ t : Fin 3, R t 0 =
              (M0 1 (e_b 1) * M0 0 (e_b ⟨t.1 + 2, by omega⟩) -
                M0 0 (e_b 1) * M0 1 (e_b ⟨t.1 + 2, by omega⟩)) * dZ⁻¹ :=
            fun _ ↦ ite_eq_left rfl
          have hR1 : ∀ t : Fin 3, R t 1 =
              (-M0 1 (e_b 0) * M0 0 (e_b ⟨t.1 + 2, by omega⟩) +
                M0 0 (e_b 0) * M0 1 (e_b ⟨t.1 + 2, by omega⟩)) * dZ⁻¹ :=
            fun _ ↦ ite_eq_right (by decide)
          have hR_comb : ∀ t : Fin 3, ∀ r : Fin 2,
              M0 r (e_b ⟨t.1 + 2, by omega⟩) = R t 0 * M0 r (e_b 0) + R t 1 * M0 r (e_b 1) := by
            intro t r
            rw [hR0 t, hR1 t]
            rcases fin2_eq_6 r with rfl | rfl
            · calc
                M0 0 (e_b ⟨t.1 + 2, _⟩) = (M0 0 (e_b ⟨t.1 + 2, _⟩) * dZ) * dZ⁻¹ := by
                  rw [mul_assoc, mul_inv_cancel₀ hdetZ, mul_one]
                _ = _ := by dsimp only [dZ]; ring
            · calc
                M0 1 (e_b ⟨t.1 + 2, _⟩) = (M0 1 (e_b ⟨t.1 + 2, _⟩) * dZ) * dZ⁻¹ := by
                  rw [mul_assoc, mul_inv_cancel₀ hdetZ, mul_one]
                _ = _ := by dsimp only [dZ]; ring
          rcases inv2x2_coeff_eq_zmod5 (M0 0 (e_b 0)) (M0 1 (e_b 0))
              (M0 0 (e_b 1)) (M0 1 (e_b 1)) hdetZ with ⟨ha00, ha01, ha10, ha11⟩
          let π : Equiv.Perm (Fin 3) := perm3Equiv6 p_idx
          let en : Fin 3 → ℕ := fun i ↦
            if i = 0 then (if emask % 2 == 0 then 1 else 4)
            else if i = 1 then (if (emask / 2) % 2 == 0 then 1 else 4)
            else (if (emask / 4) % 2 == 0 then 1 else 4)
          let ε : Fin 3 → ZMod 5 := fun i ↦ (en i : ZMod 5)
          let s₀ : ZMod 5 := (s0n : ZMod 5)
          let c₁ : ZMod 5 := (c1n : ZMod 5)
          let R' : Fin 3 → Fin 2 → ZMod 5 := fun i c ↦
            if c = 0 then ε i * s₀ * R (π i) 0 else ε i * c₁ * R (π i) 1
          have hR'0 : ∀ i : Fin 3, R' i 0 = ε i * s₀ * R (π i) 0 := fun _ ↦ ite_eq_left rfl
          have hR'1 : ∀ i : Fin 3, R' i 1 = ε i * c₁ * R (π i) 1 := fun _ ↦ ite_eq_right (by decide)
          have hmulA_eq : ∀ t : Fin 3,
              ((((M0 1 (e_b 1)).val * inv5Nat6 detNat) % 5 * (M0 0 (e_b ⟨t.1 + 2, by omega⟩)).val +
                (((5 - (M0 0 (e_b 1)).val % 5) * inv5Nat6 detNat) % 5) *
                  (M0 1 (e_b ⟨t.1 + 2, by omega⟩)).val) % 5,
               ((((5 - (M0 1 (e_b 0)).val % 5) * inv5Nat6 detNat) % 5) *
                  (M0 0 (e_b ⟨t.1 + 2, by omega⟩)).val +
                ((M0 0 (e_b 0)).val * inv5Nat6 detNat) % 5 *
                  (M0 1 (e_b ⟨t.1 + 2, by omega⟩)).val) % 5) =
              ((R t 0).val, (R t 1).val) := by
            intro t
            rw [ha00, ha01, ha10, ha11]
            have hc0 : ((((M0 1 (e_b 1) * dZ⁻¹).val * (M0 0 (e_b ⟨t.1 + 2, by omega⟩)).val +
                (-M0 0 (e_b 1) * dZ⁻¹).val * (M0 1 (e_b ⟨t.1 + 2, by omega⟩)).val : ℕ)) : ZMod 5) =
                R t 0 := by
              rw [hR0 t]
              push_cast
              rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
              dsimp only [dZ]; ring
            have hc1 : ((((-M0 1 (e_b 0) * dZ⁻¹).val * (M0 0 (e_b ⟨t.1 + 2, by omega⟩)).val +
                (M0 0 (e_b 0) * dZ⁻¹).val * (M0 1 (e_b ⟨t.1 + 2, by omega⟩)).val : ℕ)) : ZMod 5) =
                R t 1 := by
              rw [hR1 t]
              push_cast
              rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
              dsimp only [dZ]; ring
            ext <;> dsimp only
            · rw [← hc0, ZMod.val_natCast]
            · rw [← hc1, ZMod.val_natCast]
          have ht0 := hmulA_eq 0
          have ht1 := hmulA_eq 1
          have ht2 := hmulA_eq 2
          have he2 : (⟨(0 : Fin 3).1 + 2, by omega⟩ : Fin 5) = 2 := rfl
          have he3 : (⟨(1 : Fin 3).1 + 2, by omega⟩ : Fin 5) = 3 := rfl
          have he4 : (⟨(2 : Fin 3).1 + 2, by omega⟩ : Fin 5) = 4 := rfl
          rw [he2] at ht0; rw [he3] at ht1; rw [he4] at ht2
          dsimp only [detNat] at ht0 ht1 ht2 hok
          rw [ht0, ht1, ht2] at hok
          have hp_eq := perm3Arr6_eq_equiv hp_lt (fun t : Fin 3 ↦ ((R t 0).val, (R t 1).val))
          rw [hp_eq] at hok
          dsimp only at hok
          have hR'_val : ∀ i : Fin 3,
              (((en i * s0n * (R (π i) 0).val) % 5, (en i * c1n * (R (π i) 1).val) % 5)) =
                ((R' i 0).val, (R' i 1).val) := by
            intro i
            have hc0 : (((en i * s0n * (R (π i) 0).val : ℕ)) : ZMod 5) = R' i 0 := by
              rw [hR'0 i]; push_cast; rw [ZMod.natCast_zmod_val]
            have hc1 : (((en i * c1n * (R (π i) 1).val : ℕ)) : ZMod 5) = R' i 1 := by
              rw [hR'1 i]; push_cast; rw [ZMod.natCast_zmod_val]
            ext <;> dsimp only
            · rw [← hc0, ZMod.val_natCast]
            · rw [← hc1, ZMod.val_natCast]
          have hr0_eq :
              (((if emask % 2 == 0 then 1 else 4) * s0n * (R (perm3Equiv6 p_idx 0) 0).val) % 5,
               ((if emask % 2 == 0 then 1 else 4) * c1n * (R (perm3Equiv6 p_idx 0) 1).val) % 5) =
              ((R' 0 0).val, (R' 0 1).val) := hR'_val 0
          have hr1_eq :
              (((if (emask / 2) % 2 == 0 then 1 else 4) * s0n * (R (perm3Equiv6 p_idx 1) 0).val) % 5,
               ((if (emask / 2) % 2 == 0 then 1 else 4) * c1n * (R (perm3Equiv6 p_idx 1) 1).val) % 5) =
              ((R' 1 0).val, (R' 1 1).val) := hR'_val 1
          have hr2_eq :
              (((if (emask / 4) % 2 == 0 then 1 else 4) * s0n * (R (perm3Equiv6 p_idx 2) 0).val) % 5,
               ((if (emask / 4) % 2 == 0 then 1 else 4) * c1n * (R (perm3Equiv6 p_idx 2) 1).val) % 5) =
              ((R' 2 0).val, (R' 2 1).val) := hR'_val 2
          rw [(Prod.mk.inj hr0_eq).1, (Prod.mk.inj hr0_eq).2,
              (Prod.mk.inj hr1_eq).1, (Prod.mk.inj hr1_eq).2,
              (Prod.mk.inj hr2_eq).1, (Prod.mk.inj hr2_eq).2] at hok
          have hR'_ss : HasShiftScale3x2 R' := by
            by_cases hk6 : (kind == 6) = true
            · rw [ite_eq_left hk6] at hok
              simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
              rcases hok with ⟨⟨⟨⟨h01, h11⟩, h00⟩, h10⟩, h21⟩
              exact hasShiftScale3x2_of_two_z1 R'
                (zmod5_eq_zero_of_val (eq_of_beq h01))
                (zmod5_eq_zero_of_val (eq_of_beq h11))
                (fun h ↦ h00 (by rw [h]; rfl))
                (fun h ↦ h10 (by rw [h]; rfl))
                (fun h ↦ h21 (by rw [h]; rfl))
            · rw [ite_eq_right hk6] at hok
              by_cases hk7 : (kind == 7) = true
              · rw [ite_eq_left hk7] at hok
                simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
                rcases hok with ⟨⟨⟨⟨h00, h10⟩, h01⟩, h11⟩, h20⟩
                exact hasShiftScale3x2_of_two_z0 R'
                  (zmod5_eq_zero_of_val (eq_of_beq h00))
                  (zmod5_eq_zero_of_val (eq_of_beq h10))
                  (fun h ↦ h01 (by rw [h]; rfl))
                  (fun h ↦ h11 (by rw [h]; rfl))
                  (fun h ↦ h20 (by rw [h]; rfl))
              · rw [ite_eq_right hk7] at hok
                by_cases hk8 : (kind == 8) = true
                · rw [ite_eq_left hk8] at hok
                  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hok
                  rcases hok with ⟨⟨⟨⟨⟨h00, h01⟩, hnz1⟩, hnz2⟩, hp1⟩, hp2⟩
                  rw [onLineNat6_iff_zmod5, decide_eq_true_eq] at hp1 hp2
                  exact hasShiftScale3x2_of_three_prop R'
                    (fun h ↦ h00 (by rw [h]; rfl))
                    (fun h ↦ h01 (by rw [h]; rfl))
                    hp1 hp2
                    (hnz1.imp (fun h h0 ↦ h (by rw [h0]; rfl)) (fun h h0 ↦ h (by rw [h0]; rfl)))
                    (hnz2.imp (fun h h0 ↦ h (by rw [h0]; rfl)) (fun h h0 ↦ h (by rw [h0]; rfl)))
                · rw [ite_eq_right hk8] at hok
                  by_cases hk36 : Nat.ble kind 36 = true
                  · rw [ite_eq_left hk36] at hok
                    simp only [Bool.and_eq_true] at hok
                    rcases hok with ⟨⟨⟨⟨⟨e00, e01⟩, e10⟩, e11⟩, e20⟩, e21⟩
                    have hkind_ge9 : 9 ≤ kind := by
                      have hgt5 : 5 < kind := by
                        by_contra hle
                        exact hkind5 (Nat.ble_eq.mpr (by omega))
                      have hne6 : kind ≠ 6 := fun h ↦ by simp [h] at hk6
                      have hne7 : kind ≠ 7 := fun h ↦ by simp [h] at hk7
                      have hne8 : kind ≠ 8 := fun h ↦ by simp [h] at hk8
                      omega
                    have hkind_le36 : kind ≤ 36 := Nat.le_of_ble_eq_true hk36
                    have hk28 : kind - 9 < 28 := by omega
                    refine hasShiftScale3x2_of_known28 R' hk28 ?_
                    ext <;> dsimp only
                    · exact eq_of_beq e00
                    · exact eq_of_beq e01
                    · exact eq_of_beq e10
                    · exact eq_of_beq e11
                    · exact eq_of_beq e20
                    · exact eq_of_beq e21
                  · rw [ite_eq_right hk36] at hok; cases hok
          have hε_pm : ∀ i : Fin 3, ε i = 1 ∨ ε i = -1 := by
            intro i
            have h14 : en i = 1 ∨ en i = 4 := by
              rcases fin3_eq_6 i with rfl | rfl | rfl <;> (dsimp [en]; split_ifs <;> simp)
            rcases h14 with h1 | h4
            · exact Or.inl (by dsimp [ε]; rw [h1]; rfl)
            · exact Or.inr (by dsimp [ε]; rw [h4]; decide)
          have hs0_pm : s₀ = 1 ∨ s₀ = -1 := by
            dsimp [s₀, s0n]
            split_ifs
            · exact Or.inl rfl
            · exact Or.inr (by decide)
          have hc1_nz : c₁ ≠ 0 := by
            dsimp [c₁]; interval_cases c1n <;> decide
          have hR_ss : HasShiftScale3x2 R :=
            hasShiftScale3x2_of_sym R R' hR'_ss π ε s₀ c₁ hε_pm hs0_pm hc1_nz
              hR'0 hR'1
          exact Or.inr ⟨e_b, R, hdetZ, hnot_onl, hR_comb, hR_ss⟩

/-- Full `5`-column `ZMod 5` dispatcher for `M : Fin 2 → Fin 5 → ZMod 5` with
`M · 0 = (1, 0)`, `M · 1 = (0, 1)`, columns `2, 3, 4` nonzero, and `w : Fin 2 → ZMod 5` nonzero. -/
private lemma five_col_dispatch_zmod5 (M : Fin 2 → Fin 5 → ZMod 5) (w : Fin 2 → ZMod 5)
    (hM0 : M 0 0 = 1 ∧ M 1 0 = 0) (hM1 : M 0 1 = 0 ∧ M 1 1 = 1)
    (hM_nz : ∀ t : Fin 3, M 0 ⟨t.1 + 2, by omega⟩ ≠ 0 ∨ M 1 ⟨t.1 + 2, by omega⟩ ≠ 0)
    (hw_nz : w 0 ≠ 0 ∨ w 1 ≠ 0) :
    (∃ (v : Fin 2 → ZMod 5) (i_star : Fin 5),
      (v 0 ≠ 0 ∨ v 1 ≠ 0) ∧
      ∀ j : Fin 5, j ≠ i_star → v 0 * M 0 j + v 1 * M 1 j = 0) ∨
    (∃ (e : Equiv.Perm (Fin 5)) (R : Fin 3 → Fin 2 → ZMod 5),
      M 0 (e 0) * M 1 (e 1) - M 1 (e 0) * M 0 (e 1) ≠ 0 ∧
      M 0 (e 1) * w 1 - M 1 (e 1) * w 0 ≠ 0 ∧
      (∀ t : Fin 3, ∀ r : Fin 2,
        M r (e ⟨t.1 + 2, by omega⟩) = R t 0 * M r (e 0) + R t 1 * M r (e 1)) ∧
      HasShiftScale3x2 R) := by
  choose idx sgn hidx_lt hsgn_pm hM_eq0 hM_eq1 using
    fun t : Fin 3 ↦ exists_half12_of_nz (M 0 ⟨t.1 + 2, by omega⟩) (M 1 ⟨t.1 + 2, by omega⟩) (hM_nz t)
  rcases sort3_indices_6 idx with ⟨σ, h01, h12⟩
  rcases exists_line6_of_nz (w 0) (w 1) hw_nz with ⟨il, cw, hil_lt, hcw_nz, hw0, hw1⟩
  let i2 := idx (σ 0); let i3 := idx (σ 1); let i4 := idx (σ 2)
  have hi2 : i2 < 12 := hidx_lt (σ 0)
  have hi3 : i3 < 12 := hidx_lt (σ 1)
  have hi4 : i4 < 12 := hidx_lt (σ 2)
  rcases exists_verifyWord6_of_sorted h01 h12 hi4 hil_lt with ⟨word, hword⟩
  -- Permute `{2, 3, 4}` in `Fin 5` according to `σ : Equiv.Perm (Fin 3)`:
  let eσ : Equiv.Perm (Fin 5) :=
    { toFun := fun j ↦
        if h : j.1 < 2 then j
        else ⟨(σ ⟨j.1 - 2, by omega⟩).1 + 2, by omega⟩
      invFun := fun j ↦
        if h : j.1 < 2 then j
        else ⟨(σ.symm ⟨j.1 - 2, by omega⟩).1 + 2, by omega⟩
      left_inv := fun j ↦ by
        by_cases h : j.1 < 2
        · simp [h]
        · have h2 : ¬ ((σ ⟨j.1 - 2, by omega⟩).1 + 2 < 2) := by omega
          simp only [h, h2, ↓reduceDIte]
          ext; dsimp
          have : (⟨(σ ⟨j.1 - 2, by omega⟩).1 + 2 - 2, by omega⟩ : Fin 3) = σ ⟨j.1 - 2, by omega⟩ := by
            ext; dsimp; omega
          rw [this, σ.symm_apply_apply]; dsimp; omega
      right_inv := fun j ↦ by
        by_cases h : j.1 < 2
        · simp [h]
        · have h2 : ¬ ((σ.symm ⟨j.1 - 2, by omega⟩).1 + 2 < 2) := by omega
          simp only [h, h2, ↓reduceDIte]
          ext; dsimp
          have : (⟨(σ.symm ⟨j.1 - 2, by omega⟩).1 + 2 - 2, by omega⟩ : Fin 3) =
              σ.symm ⟨j.1 - 2, by omega⟩ := by ext; dsimp; omega
          rw [this, σ.apply_symm_apply]; dsimp; omega }
  let η : Fin 5 → ZMod 5 := fun j ↦
    if h : j.1 < 2 then 1 else sgn (σ ⟨j.1 - 2, by omega⟩)
  have hη_pm : ∀ j : Fin 5, η j = 1 ∨ η j = -1 := by
    intro j; dsimp [η]; split_ifs
    · exact Or.inl rfl
    · exact hsgn_pm _
  have hη_sq : ∀ j : Fin 5, η j * η j = 1 := by
    intro j; rcases hη_pm j with h | h <;> rw [h] <;> ring
  have hη_nz : ∀ j : Fin 5, η j ≠ 0 := by
    intro j h0; have := hη_sq j; rw [h0, zero_mul] at this
    exact (by decide : (0 : ZMod 5) ≠ 1) this
  let M0 : Fin 2 → Fin 5 → ZMod 5 := mkCanonM5 i2 i3 i4
  have hM_rel : ∀ (r : Fin 2) (j : Fin 5), M r (eσ j) = η j * M0 r j := by
    intro r j
    fin_cases j
    · dsimp [eσ, η, M0, mkCanonM5]; rcases fin2_eq_6 r with rfl | rfl <;> simp [hM0.1, hM0.2]
    · dsimp [eσ, η, M0, mkCanonM5]; rcases fin2_eq_6 r with rfl | rfl <;> simp [hM1.1, hM1.2]
    · dsimp [eσ, η, M0, mkCanonM5, i2]
      rcases fin2_eq_6 r with rfl | rfl
      · simpa using hM_eq0 (σ 0)
      · simpa using hM_eq1 (σ 0)
    · dsimp [eσ, η, M0, mkCanonM5, i3]
      rcases fin2_eq_6 r with rfl | rfl
      · simpa using hM_eq0 (σ 1)
      · simpa using hM_eq1 (σ 1)
    · dsimp [eσ, η, M0, mkCanonM5, i4]
      rcases fin2_eq_6 r with rfl | rfl
      · simpa using hM_eq0 (σ 2)
      · simpa using hM_eq1 (σ 2)
  rcases verifyWord6_sound hi2 hi3 hi4 hil_lt hword with
    ⟨v, i_star, hv_nz, hv_rest⟩ | ⟨e_b, R0, hdet0, hnot_onl0, hcomb0, hR0_ss⟩
  · refine Or.inl ⟨v, eσ i_star, hv_nz, fun j hj ↦ ?_⟩
    have hne : eσ.symm j ≠ i_star := fun h ↦ hj (by rw [← h, eσ.apply_symm_apply])
    have h0 := hv_rest (eσ.symm j) hne
    have hrel0 := hM_rel 0 (eσ.symm j); rw [eσ.apply_symm_apply] at hrel0
    have hrel1 := hM_rel 1 (eσ.symm j); rw [eσ.apply_symm_apply] at hrel1
    rw [hrel0, hrel1]
    calc
      v 0 * (η (eσ.symm j) * M0 0 (eσ.symm j)) + v 1 * (η (eσ.symm j) * M0 1 (eσ.symm j))
        = η (eσ.symm j) * (v 0 * M0 0 (eσ.symm j) + v 1 * M0 1 (eσ.symm j)) := by ring
      _ = 0 := by rw [h0, mul_zero]
  · let e : Equiv.Perm (Fin 5) := e_b.trans eσ
    let R : Fin 3 → Fin 2 → ZMod 5 := fun t c ↦
      if c = 0 then η (e_b ⟨t.1 + 2, by omega⟩) * η (e_b 0) * R0 t 0
      else η (e_b ⟨t.1 + 2, by omega⟩) * η (e_b 1) * R0 t 1
    have hR0 : ∀ t : Fin 3, R t 0 = η (e_b ⟨t.1 + 2, by omega⟩) * η (e_b 0) * R0 t 0 :=
      fun _ ↦ ite_eq_left rfl
    have hR1 : ∀ t : Fin 3, R t 1 = η (e_b ⟨t.1 + 2, by omega⟩) * η (e_b 1) * R0 t 1 :=
      fun _ ↦ ite_eq_right (by decide)
    refine Or.inr ⟨e, R, ?_, ?_, ?_, ?_⟩
    · change M 0 (eσ (e_b 0)) * M 1 (eσ (e_b 1)) - M 1 (eσ (e_b 0)) * M 0 (eσ (e_b 1)) ≠ 0
      rw [hM_rel 0 (e_b 0), hM_rel 1 (e_b 0), hM_rel 0 (e_b 1), hM_rel 1 (e_b 1)]
      have hfac : η (e_b 0) * M0 0 (e_b 0) * (η (e_b 1) * M0 1 (e_b 1)) -
          η (e_b 0) * M0 1 (e_b 0) * (η (e_b 1) * M0 0 (e_b 1)) =
          (η (e_b 0) * η (e_b 1)) * (M0 0 (e_b 0) * M0 1 (e_b 1) - M0 1 (e_b 0) * M0 0 (e_b 1)) := by
        ring
      rw [hfac]
      exact mul_ne_zero (mul_ne_zero (hη_nz _) (hη_nz _)) hdet0
    · change M 0 (eσ (e_b 1)) * w 1 - M 1 (eσ (e_b 1)) * w 0 ≠ 0
      rw [hM_rel 0 (e_b 1), hM_rel 1 (e_b 1), hw0, hw1]
      have hfac : η (e_b 1) * M0 0 (e_b 1) * (cw * (line6Z5 il).2) -
          η (e_b 1) * M0 1 (e_b 1) * (cw * (line6Z5 il).1) =
          (η (e_b 1) * cw) * (M0 0 (e_b 1) * (line6Z5 il).2 - M0 1 (e_b 1) * (line6Z5 il).1) := by
        ring
      rw [hfac]
      exact mul_ne_zero (mul_ne_zero (hη_nz _) hcw_nz) (by simpa [mkCanonL0] using hnot_onl0)
    · intro t r
      change M r (eσ (e_b ⟨t.1 + 2, by omega⟩)) =
        R t 0 * M r (eσ (e_b 0)) + R t 1 * M r (eσ (e_b 1))
      rw [hM_rel r (e_b ⟨t.1 + 2, by omega⟩), hM_rel r (e_b 0), hM_rel r (e_b 1), hR0 t, hR1 t]
      have hc0 := hcomb0 t r
      change M0 r (e_b ⟨t.1 + 2, by omega⟩) =
        R0 t 0 * M0 r (e_b 0) + R0 t 1 * M0 r (e_b 1) at hc0
      rw [hc0]
      calc
        η (e_b ⟨t.1 + 2, by omega⟩) * (R0 t 0 * M0 r (e_b 0) + R0 t 1 * M0 r (e_b 1))
          = η (e_b ⟨t.1 + 2, by omega⟩) * (η (e_b 0) * η (e_b 0)) * R0 t 0 * M0 r (e_b 0) +
            η (e_b ⟨t.1 + 2, by omega⟩) * (η (e_b 1) * η (e_b 1)) * R0 t 1 * M0 r (e_b 1) := by
              rw [hη_sq (e_b 0), hη_sq (e_b 1)]; ring
        _ = _ := by ring
    · refine hasShiftScale3x2_of_sym R R0 hR0_ss (Equiv.refl _)
        (fun i ↦ η (e_b ⟨i.1 + 2, by omega⟩)) (η (e_b 0)) (η (e_b 1))
        (fun i ↦ hη_pm _) (hη_pm _) (hη_nz _) (fun i ↦ ?_) (fun i ↦ ?_)
      · dsimp only [Equiv.refl_apply]; rw [hR0 i]
        calc R0 i 0 = (η (e_b ⟨i.1 + 2, by omega⟩) * η (e_b ⟨i.1 + 2, by omega⟩)) *
              (η (e_b 0) * η (e_b 0)) * R0 i 0 := by rw [hη_sq, hη_sq]; ring
          _ = _ := by ring
      · dsimp only [Equiv.refl_apply]; rw [hR1 i]
        calc R0 i 1 = (η (e_b ⟨i.1 + 2, by omega⟩) * η (e_b ⟨i.1 + 2, by omega⟩)) *
              (η (e_b 1) * η (e_b 1)) * R0 i 1 := by rw [hη_sq, hη_sq]; ring
          _ = _ := by ring

/-! #### `s_cnt = 2` (`4`-Column) Finite Dispatcher -/

private def fourPairArr6 (b : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  match b with
  | 0 => (0, 1, 2, 3) | 1 => (0, 2, 1, 3) | 2 => (0, 3, 1, 2)
  | 3 => (1, 2, 0, 3) | 4 => (1, 3, 0, 2) | _ => (2, 3, 0, 1)

private def fourPairFun4 (b : ℕ) (x : Fin 4) : Fin 4 :=
  let (i0, i1, k0, k1) := fourPairArr6 b
  match x.1 with
  | 0 => ⟨i0 % 4, Nat.mod_lt _ (by omega)⟩
  | 1 => ⟨i1 % 4, Nat.mod_lt _ (by omega)⟩
  | 2 => ⟨k0 % 4, Nat.mod_lt _ (by omega)⟩
  | _ => ⟨k1 % 4, Nat.mod_lt _ (by omega)⟩

private lemma fourPairFun4_bijective {b : ℕ} (hb : b < 6) :
    Function.Bijective (fourPairFun4 b) := by
  have hsurj : Function.Surjective (fourPairFun4 b) := by
    interval_cases b <;> decide
  exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩

private noncomputable def fourPairEquiv4 {b : ℕ} (hb : b < 6) : Equiv.Perm (Fin 4) :=
  Equiv.ofBijective (fourPairFun4 b) (fourPairFun4_bijective hb)

private lemma fourPairEquiv4_vals {b : ℕ} (hb : b < 6) :
    ((fourPairEquiv4 hb 0).val, (fourPairEquiv4 hb 1).val,
     (fourPairEquiv4 hb 2).val, (fourPairEquiv4 hb 3).val) = fourPairArr6 b := by
  change ((fourPairFun4 b 0).val, (fourPairFun4 b 1).val,
    (fourPairFun4 b 2).val, (fourPairFun4 b 3).val) = fourPairArr6 b
  interval_cases b <;> rfl

private def getCol4Nat6 (c2 c3 : ℕ × ℕ) (i : ℕ) : ℕ × ℕ :=
  match i with | 0 => (1, 0) | 1 => (0, 1) | 2 => c2 | _ => c3

private def checkFourColsNat6 (a2 b2 a3 b3 : ℕ) : Bool :=
  if (a2 == 0 && b2 == 0) || (a3 == 0 && b3 == 0) then true
  else
    let c2 := (a2, b2); let c3 := (a3, b3)
    ((List.range 6).any fun li ↦
      let ln := line6Arr6 li
      [0, 1, 2, 3].any fun i_star ↦
        [0, 1, 2, 3].all fun j ↦ j == i_star || onLineNat6 (getCol4Nat6 c2 c3 j) ln) ||
    ((List.range 6).any fun b ↦
      let (i0, i1, k0, k1) := fourPairArr6 b
      let u := getCol4Nat6 c2 c3 i0
      let v := getCol4Nat6 c2 c3 i1
      let det := (u.1 * v.2 + (5 - (u.2 * v.1) % 5)) % 5
      if det == 0 then false
      else
        let idet := inv5Nat6 det
        let a00 := (v.2 * idet) % 5; let a01 := ((5 - v.1 % 5) * idet) % 5
        let a10 := ((5 - u.2 % 5) * idet) % 5; let a11 := (u.1 * idet) % 5
        let w0 := getCol4Nat6 c2 c3 k0; let w1 := getCol4Nat6 c2 c3 k1
        let r00 := (a00 * w0.1 + a01 * w0.2) % 5; let r01 := (a10 * w0.1 + a11 * w0.2) % 5
        let r10 := (a00 * w1.1 + a01 * w1.2) % 5; let r11 := (a10 * w1.1 + a11 * w1.2) % 5
        (r00 != 0 || r01 != 0) && (r10 != 0 || r11 != 0) &&
        (r00 != 0 || r10 != 0) && (r01 != 0 || r11 != 0))

private lemma checkFourColsNat6_ok :
    ([0, 1, 2, 3, 4].all fun a2 ↦ [0, 1, 2, 3, 4].all fun b2 ↦
     [0, 1, 2, 3, 4].all fun a3 ↦ [0, 1, 2, 3, 4].all fun b3 ↦
       checkFourColsNat6 a2 b2 a3 b3) = true := by decide

private def mkCanonM4 (c2 c3 : ZMod 5 × ZMod 5) (r : Fin 2) (j : Fin 4) : ZMod 5 :=
  match j.1 with
  | 0 => if r = 0 then 1 else 0
  | 1 => if r = 0 then 0 else 1
  | 2 => if r = 0 then c2.1 else c2.2
  | _ => if r = 0 then c3.1 else c3.2

private lemma four_col_dispatch_zmod5 (c2 c3 : ZMod 5 × ZMod 5)
    (hc2 : c2.1 ≠ 0 ∨ c2.2 ≠ 0) (hc3 : c3.1 ≠ 0 ∨ c3.2 ≠ 0) :
    (∃ (v : Fin 2 → ZMod 5) (i_star : Fin 4),
      (v 0 ≠ 0 ∨ v 1 ≠ 0) ∧
      ∀ j : Fin 4, j ≠ i_star → v 0 * mkCanonM4 c2 c3 0 j + v 1 * mkCanonM4 c2 c3 1 j = 0) ∨
    (∃ (e_b : Equiv.Perm (Fin 4)) (R : Fin 2 → Fin 2 → ZMod 5),
      mkCanonM4 c2 c3 0 (e_b 0) * mkCanonM4 c2 c3 1 (e_b 1) -
        mkCanonM4 c2 c3 1 (e_b 0) * mkCanonM4 c2 c3 0 (e_b 1) ≠ 0 ∧
      (∀ t : Fin 2, ∀ r : Fin 2,
        mkCanonM4 c2 c3 r (e_b ⟨t.1 + 2, by omega⟩) =
          R t 0 * mkCanonM4 c2 c3 r (e_b 0) + R t 1 * mkCanonM4 c2 c3 r (e_b 1)) ∧
      (∀ i : Fin 2, ∃ a : Fin 2, R i a ≠ 0) ∧
      (∀ a : Fin 2, ∃ i : Fin 2, R i a ≠ 0)) := by
  let M0 := mkCanonM4 c2 c3
  have hm : ∀ z : ZMod 5, z.val ∈ ([0, 1, 2, 3, 4] : List ℕ) := by
    intro z; have := ZMod.val_lt z; interval_cases z.val <;> simp
  have h := checkFourColsNat6_ok
  rw [List.all_eq_true] at h; have h1 := h c2.1.val (hm _)
  rw [List.all_eq_true] at h1; have h2 := h1 c2.2.val (hm _)
  rw [List.all_eq_true] at h2; have h3 := h2 c3.1.val (hm _)
  rw [List.all_eq_true] at h3; have h4 := h3 c3.2.val (hm _)
  unfold checkFourColsNat6 at h4
  have hcond : ((c2.1.val == 0 && c2.2.val == 0) || (c3.1.val == 0 && c3.2.val == 0)) = false := by
    rw [Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.and_eq_false_iff]
    constructor
    · rcases hc2 with ha | hb
      · exact Or.inl (beq_false_of_ne fun h0 ↦ ha (zmod5_eq_zero_of_val h0))
      · exact Or.inr (beq_false_of_ne fun h0 ↦ hb (zmod5_eq_zero_of_val h0))
    · rcases hc3 with ha | hb
      · exact Or.inl (beq_false_of_ne fun h0 ↦ ha (zmod5_eq_zero_of_val h0))
      · exact Or.inr (beq_false_of_ne fun h0 ↦ hb (zmod5_eq_zero_of_val h0))
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at h4
  have hM0_val : ∀ j : Fin 4,
      ((M0 0 j).val, (M0 1 j).val) = getCol4Nat6 (c2.1.val, c2.2.val) (c3.1.val, c3.2.val) j.1 := by
    intro j; fin_cases j <;> rfl
  rcases h4 with hcoloop | hbasis
  · rw [List.any_eq_true] at hcoloop
    rcases hcoloop with ⟨li, hli_mem, hist⟩
    have hli_lt : li < 6 := List.mem_range.mp hli_mem
    rw [List.any_eq_true] at hist
    rcases hist with ⟨isn, hisn_mem, hall⟩
    have hisn_lt : isn < 4 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hisn_mem; omega
    let ln := line6Z5 li
    let v : Fin 2 → ZMod 5 := ![ln.2, -ln.1]
    have hv_nz : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      rcases line6Z5_nz hli_lt with h1' | h2'
      · exact Or.inr (neg_ne_zero.mpr h1')
      · exact Or.inl h2'
    refine Or.inl ⟨v, ⟨isn, hisn_lt⟩, hv_nz, fun j hj ↦ ?_⟩
    rw [List.all_eq_true] at hall
    have hj_mem : j.1 ∈ ([0, 1, 2, 3] : List ℕ) := by fin_cases j <;> simp
    have hj_ok := hall j.1 hj_mem
    have hj_neq : (j.1 == isn) = false := beq_false_of_ne fun heq ↦ hj (Fin.ext heq)
    simp only [hj_neq, Bool.false_or] at hj_ok
    rw [← hM0_val j, ← line6Z5_val hli_lt, onLineNat6_iff_zmod5, decide_eq_true_eq] at hj_ok
    dsimp [v, ln]; rw [sub_eq_zero] at hj_ok; linear_combination hj_ok
  · rw [List.any_eq_true] at hbasis
    rcases hbasis with ⟨b, hb_mem, hok⟩
    have hb_lt : b < 6 := List.mem_range.mp hb_mem
    let e_b := fourPairEquiv4 hb_lt
    rw [← fourPairEquiv4_vals hb_lt] at hok
    dsimp only at hok
    rw [← hM0_val (e_b 0), ← hM0_val (e_b 1), ← hM0_val (e_b 2), ← hM0_val (e_b 3)] at hok
    set detNat := ((M0 0 (e_b 0)).val * (M0 1 (e_b 1)).val +
        (5 - ((M0 1 (e_b 0)).val * (M0 0 (e_b 1)).val) % 5)) % 5
    by_cases hdet0 : (detNat == 0) = true
    · rw [ite_eq_left hdet0] at hok; cases hok
    · rw [ite_eq_right hdet0] at hok
      simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hok
      have hdetZ : M0 0 (e_b 0) * M0 1 (e_b 1) - M0 1 (e_b 0) * M0 0 (e_b 1) ≠ 0 := by
        have hdet0F := Bool.eq_false_iff.mpr hdet0
        have hiff := det5Nat_zero_iff (M0 0 (e_b 0)) (M0 1 (e_b 0)) (M0 0 (e_b 1)) (M0 1 (e_b 1))
        dsimp [detNat] at hdet0F; rw [hiff] at hdet0F; exact of_decide_eq_false hdet0F
      let dZ := M0 0 (e_b 0) * M0 1 (e_b 1) - M0 1 (e_b 0) * M0 0 (e_b 1)
      let R : Fin 2 → Fin 2 → ZMod 5 := fun t c ↦
        let kt : Fin 4 := e_b ⟨t.1 + 2, by omega⟩
        if c = 0 then (M0 1 (e_b 1) * M0 0 kt - M0 0 (e_b 1) * M0 1 kt) * dZ⁻¹
        else (-M0 1 (e_b 0) * M0 0 kt + M0 0 (e_b 0) * M0 1 kt) * dZ⁻¹
      have hR0 : ∀ t : Fin 2, R t 0 =
          (M0 1 (e_b 1) * M0 0 (e_b ⟨t.1 + 2, by omega⟩) -
            M0 0 (e_b 1) * M0 1 (e_b ⟨t.1 + 2, by omega⟩)) * dZ⁻¹ :=
        fun _ ↦ ite_eq_left rfl
      have hR1 : ∀ t : Fin 2, R t 1 =
          (-M0 1 (e_b 0) * M0 0 (e_b ⟨t.1 + 2, by omega⟩) +
            M0 0 (e_b 0) * M0 1 (e_b ⟨t.1 + 2, by omega⟩)) * dZ⁻¹ :=
        fun _ ↦ ite_eq_right (by decide)
      have hR_comb : ∀ t : Fin 2, ∀ r : Fin 2,
          M0 r (e_b ⟨t.1 + 2, by omega⟩) = R t 0 * M0 r (e_b 0) + R t 1 * M0 r (e_b 1) := by
        intro t r
        rw [hR0 t, hR1 t]
        rcases fin2_eq_6 r with rfl | rfl <;>
          (calc M0 _ (e_b ⟨t.1 + 2, _⟩) = (M0 _ (e_b ⟨t.1 + 2, _⟩) * dZ) * dZ⁻¹ := by
                  rw [mul_assoc, mul_inv_cancel₀ hdetZ, mul_one]
             _ = _ := by dsimp only [dZ]; ring)
      rcases inv2x2_coeff_eq_zmod5 (M0 0 (e_b 0)) (M0 1 (e_b 0))
          (M0 0 (e_b 1)) (M0 1 (e_b 1)) hdetZ with ⟨ha00, ha01, ha10, ha11⟩
      dsimp only [detNat] at ha00 ha01 ha10 ha11 hok
      rw [ha00, ha01, ha10, ha11] at hok
      have hvalR : ∀ (t : Fin 2),
          (((M0 1 (e_b 1) * dZ⁻¹).val * (M0 0 (e_b ⟨t.1 + 2, by omega⟩)).val +
            (-M0 0 (e_b 1) * dZ⁻¹).val * (M0 1 (e_b ⟨t.1 + 2, by omega⟩)).val) % 5 = (R t 0).val) ∧
          (((-M0 1 (e_b 0) * dZ⁻¹).val * (M0 0 (e_b ⟨t.1 + 2, by omega⟩)).val +
            (M0 0 (e_b 0) * dZ⁻¹).val * (M0 1 (e_b ⟨t.1 + 2, by omega⟩)).val) % 5 = (R t 1).val) := by
        intro t
        have hc0 : ((((M0 1 (e_b 1) * dZ⁻¹).val * (M0 0 (e_b ⟨t.1 + 2, by omega⟩)).val +
            (-M0 0 (e_b 1) * dZ⁻¹).val * (M0 1 (e_b ⟨t.1 + 2, by omega⟩)).val : ℕ)) : ZMod 5) =
            R t 0 := by
          rw [hR0 t]
          push_cast
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          dsimp only [dZ]; ring
        have hc1 : ((((-M0 1 (e_b 0) * dZ⁻¹).val * (M0 0 (e_b ⟨t.1 + 2, by omega⟩)).val +
            (M0 0 (e_b 0) * dZ⁻¹).val * (M0 1 (e_b ⟨t.1 + 2, by omega⟩)).val : ℕ)) : ZMod 5) =
            R t 1 := by
          rw [hR1 t]
          push_cast
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          dsimp only [dZ]; ring
        exact ⟨by rw [← hc0, ZMod.val_natCast], by rw [← hc1, ZMod.val_natCast]⟩
      have hv0 := hvalR 0; have hv1 := hvalR 1
      have he2 : (⟨(0 : Fin 2).1 + 2, by omega⟩ : Fin 4) = 2 := rfl
      have he3 : (⟨(1 : Fin 2).1 + 2, by omega⟩ : Fin 4) = 3 := rfl
      rw [he2] at hv0; rw [he3] at hv1
      rw [hv0.1, hv0.2, hv1.1, hv1.2] at hok
      rcases hok with ⟨⟨⟨hr0, hr1⟩, hc0⟩, hc1⟩
      refine Or.inr ⟨e_b, R, hdetZ, hR_comb, ?_, ?_⟩
      · intro i; rcases fin2_eq_6 i with rfl | rfl
        · rcases hr0 with h | h
          · exact ⟨0, fun h0 ↦ h (by rw [h0]; rfl)⟩
          · exact ⟨1, fun h0 ↦ h (by rw [h0]; rfl)⟩
        · rcases hr1 with h | h
          · exact ⟨0, fun h0 ↦ h (by rw [h0]; rfl)⟩
          · exact ⟨1, fun h0 ↦ h (by rw [h0]; rfl)⟩
      · intro a; rcases fin2_eq_6 a with rfl | rfl
        · rcases hc0 with h | h
          · exact ⟨0, fun h0 ↦ h (by rw [h0]; rfl)⟩
          · exact ⟨1, fun h0 ↦ h (by rw [h0]; rfl)⟩
        · rcases hc1 with h | h
          · exact ⟨0, fun h0 ↦ h (by rw [h0]; rfl)⟩
          · exact ⟨1, fun h0 ↦ h (by rw [h0]; rfl)⟩

/-! ### Section 3: Proof of `six_torus_below_fifth_generator_structure` -/

private def p1Idx6 (a b : ZMod 5) : Fin 6 :=
  if a = 0 then ⟨5, by omega⟩
  else ⟨(b * a⁻¹).val, lt_trans (ZMod.val_lt _) (by omega)⟩

private def p1DualVec6 (l : Fin 6) : ZMod 5 × ZMod 5 :=
  if l.1 = 5 then (1, 0) else (-(l.1 : ZMod 5), 1)

private lemma p1Idx6_eq_iff (a b c d : ZMod 5)
    (hab : a ≠ 0 ∨ b ≠ 0) (hcd : c ≠ 0 ∨ d ≠ 0) :
    (a * d - b * c = 0) ↔ p1Idx6 a b = p1Idx6 c d := by
  dsimp [p1Idx6]
  by_cases ha : a = 0
  · subst ha; simp only [↓reduceIte, zero_mul, zero_sub, neg_eq_zero]
    have hb : b ≠ 0 := hab.resolve_left (not_not_intro rfl)
    by_cases hc : c = 0
    · subst hc; simp
    · simp only [hc, ↓reduceIte]
      refine iff_of_false (fun h0 ↦ ?_) (fun heq ↦ ?_)
      · rcases mul_eq_zero.mp h0 with h | h
        · exact hb h
        · exact hc h
      · have hv := congrArg Fin.val heq; dsimp at hv
        have hlt : (d * c⁻¹).val < 5 := ZMod.val_lt _
        omega
  · simp only [ha, ↓reduceIte]
    by_cases hc : c = 0
    · subst hc
      have hd : d ≠ 0 := hcd.resolve_left (not_not_intro rfl)
      simp only [↓reduceIte, mul_zero, sub_zero]
      refine iff_of_false (fun h0 ↦ ?_) (fun heq ↦ ?_)
      · rcases mul_eq_zero.mp h0 with h | h
        · exact ha h
        · exact hd h
      · have hv := congrArg Fin.val heq; dsimp at hv
        have hlt : (b * a⁻¹).val < 5 := ZMod.val_lt _
        omega
    · simp only [hc, ↓reduceIte, Fin.ext_iff]
      have hval_inj : ((b * a⁻¹).val = (d * c⁻¹).val) ↔ b * a⁻¹ = d * c⁻¹ :=
        ⟨fun h ↦ by rw [← ZMod.natCast_zmod_val (b * a⁻¹), h, ZMod.natCast_zmod_val],
         congrArg ZMod.val⟩
      rw [hval_inj]
      constructor
      · intro h0
        apply mul_right_cancel₀ ha
        rw [mul_assoc, inv_mul_cancel₀ ha, mul_one]
        apply mul_right_cancel₀ hc
        calc
          b * c = a * d := (sub_eq_zero.mp h0).symm
          _ = d * (c⁻¹ * c) * a := by rw [inv_mul_cancel₀ hc, mul_one, mul_comm]
          _ = d * c⁻¹ * a * c := by ring
      · intro hq
        have heq : a * d = b * c := by
          calc
            a * d = a * (d * (c⁻¹ * c)) := by rw [inv_mul_cancel₀ hc, mul_one]
            _ = a * ((d * c⁻¹) * c) := by ring
            _ = a * ((b * a⁻¹) * c) := by rw [← hq]
            _ = b * (a⁻¹ * a) * c := by ring
            _ = b * c := by rw [inv_mul_cancel₀ ha, mul_one]
        rw [heq, sub_self]

private lemma p1DualVec6_dot_nz (a b : ZMod 5) (l : Fin 6)
    (hab : a ≠ 0 ∨ b ≠ 0) (hne : p1Idx6 a b ≠ l) :
    a * (p1DualVec6 l).1 + b * (p1DualVec6 l).2 ≠ 0 := by
  dsimp [p1Idx6, p1DualVec6] at hne ⊢
  by_cases hl5 : l.1 = 5
  · simp only [hl5, ↓reduceIte, mul_one, mul_zero, add_zero]
    intro ha0
    apply hne
    simp only [ha0, ↓reduceIte]
    ext; dsimp; exact hl5.symm
  · simp only [hl5, ↓reduceIte, mul_one]
    have hl_lt5 : l.1 < 5 := by omega
    by_cases ha0 : a = 0
    · subst ha0; simp only [zero_mul, zero_add]
      exact hab.resolve_left (not_not_intro rfl)
    · simp only [ha0, ↓reduceIte] at hne
      intro hdot
      apply hne
      ext; dsimp
      have hba : b * a⁻¹ = (l.1 : ZMod 5) := by
        have hb_eq : b = a * (l.1 : ZMod 5) := by linear_combination hdot
        rw [hb_eq, mul_comm a, mul_assoc, mul_inv_cancel₀ ha0, mul_one]
      rw [hba, ZMod.val_natCast_of_lt hl_lt5]

private lemma lift_basis_zmod5_to_int (u : Fin 2 → Fin 2 → ℤ)
    (hdet : (u 0 0 : ZMod 5) * (u 1 1 : ZMod 5) - (u 1 0 : ZMod 5) * (u 0 1 : ZMod 5) ≠ 0)
    (y : Fin 2 → ZMod 5) :
    ∃ z : Fin 2 → ℤ,
      ∀ a : Fin 2, (((z 0 * u 0 a + z 1 * u 1 a : ℤ)) : ZMod 5) = y a := by
  let d : ZMod 5 := (u 0 0 : ZMod 5) * (u 1 1 : ZMod 5) - (u 1 0 : ZMod 5) * (u 0 1 : ZMod 5)
  let z0 : ZMod 5 := (y 0 * (u 1 1 : ZMod 5) - y 1 * (u 1 0 : ZMod 5)) * d⁻¹
  let z1 : ZMod 5 := (-y 0 * (u 0 1 : ZMod 5) + y 1 * (u 0 0 : ZMod 5)) * d⁻¹
  refine ⟨![(z0.val : ℤ), (z1.val : ℤ)], fun a ↦ ?_⟩
  rcases fin2_eq_6 a with rfl | rfl
  · dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    calc
      z0 * (u 0 0 : ZMod 5) + z1 * (u 1 0 : ZMod 5) = (y 0 * d) * d⁻¹ := by
        dsimp [z0, z1, d]; ring
      _ = y 0 := by rw [mul_assoc, mul_inv_cancel₀ hdet, mul_one]
  · dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    calc
      z0 * (u 0 1 : ZMod 5) + z1 * (u 1 1 : ZMod 5) = (y 1 * d) * d⁻¹ := by
        dsimp [z0, z1, d]; ring
      _ = y 1 := by rw [mul_assoc, mul_inv_cancel₀ hdet, mul_one]

private lemma perm_two_to_front_6 {j₀ j₁ : Fin 6} (hne : j₀ ≠ j₁) :
    ∃ e : Equiv.Perm (Fin 6), e 0 = j₀ ∧ e 1 = j₁ := by
  let s0 : Equiv.Perm (Fin 6) := Equiv.swap 0 j₀
  have hj1' : s0 j₁ ≠ 0 := by
    intro h0
    apply hne
    have := s0.injective (h0.trans (Equiv.swap_apply_right 0 j₀).symm)
    exact this.symm
  let s1 : Equiv.Perm (Fin 6) := Equiv.swap 1 (s0 j₁)
  refine ⟨s1.trans s0, ?_, ?_⟩
  · dsimp [s1, s0]
    have h01 : (0 : Fin 6) ≠ 1 := by decide
    rw [Equiv.swap_apply_of_ne_of_ne h01 hj1'.symm, Equiv.swap_apply_left]
  · dsimp [s1, s0]
    rw [Equiv.swap_apply_left, Equiv.swap_apply_self]

private lemma exists_perm_card2_fin4 (P : Fin 4 → Prop) [DecidablePred P]
    (hc : (Finset.univ.filter P).card = 2) :
    ∃ σ : Equiv.Perm (Fin 4), P (σ 0) ∧ P (σ 1) ∧ ¬ P (σ 2) ∧ ¬ P (σ 3) := by
  rcases Finset.card_eq_two.mp hc with ⟨z0, z1, hz_ne, hz_eq⟩
  have hcompl : ((Finset.univ.filter P)ᶜ : Finset (Fin 4)).card = 2 := by
    rw [Finset.card_compl, Fintype.card_fin, hc]
  rcases Finset.card_eq_two.mp hcompl with ⟨n0, n1, hn_ne, hn_eq⟩
  have hz0P : P z0 := (Finset.mem_filter.mp (by rw [hz_eq]; simp)).2
  have hz1P : P z1 := (Finset.mem_filter.mp (by rw [hz_eq]; simp)).2
  have hn0P : ¬ P n0 := by
    have : n0 ∈ (Finset.univ.filter P)ᶜ := by rw [hn_eq]; simp
    exact fun h ↦ (Finset.mem_compl.mp this) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hn1P : ¬ P n1 := by
    have : n1 ∈ (Finset.univ.filter P)ᶜ := by rw [hn_eq]; simp
    exact fun h ↦ (Finset.mem_compl.mp this) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  let f : Fin 4 → Fin 4 := ![z0, z1, n0, n1]
  have hdisj00 : z0 ≠ n0 := fun h ↦ hn0P (h ▸ hz0P)
  have hdisj01 : z0 ≠ n1 := fun h ↦ hn1P (h ▸ hz0P)
  have hdisj10 : z1 ≠ n0 := fun h ↦ hn0P (h ▸ hz1P)
  have hdisj11 : z1 ≠ n1 := fun h ↦ hn1P (h ▸ hz1P)
  have hinj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp [f] at hab ⊢
    · exact False.elim (hz_ne hab)
    · exact False.elim (hdisj00 hab)
    · exact False.elim (hdisj01 hab)
    · exact False.elim (hz_ne hab.symm)
    · exact False.elim (hdisj10 hab)
    · exact False.elim (hdisj11 hab)
    · exact False.elim (hdisj00 hab.symm)
    · exact False.elim (hdisj10 hab.symm)
    · exact False.elim (hn_ne hab)
    · exact False.elim (hdisj01 hab.symm)
    · exact False.elim (hdisj11 hab.symm)
    · exact False.elim (hn_ne hab.symm)
  let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective f ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  exact ⟨σ, hz0P, hz1P, hn0P, hn1P⟩

private lemma primitive_dir_of_nonzero_pair (a : Fin 2 → ℤ) (ha : ∃ r : Fin 2, a r ≠ 0) :
    ∃ (w : Fin 2 → ℤ) (g : ℤ),
      g ≠ 0 ∧
      (∀ r : Fin 2, a r = g * w r) ∧
      ((w 0 : ZMod 5) ≠ 0 ∨ (w 1 : ZMod 5) ≠ 0) := by
  let d : ℕ := Int.gcd (a 0) (a 1)
  have hd_pos : 0 < d := by
    rcases ha with ⟨r, hr⟩
    rcases fin2_eq_6 r with rfl | rfl
    · exact Nat.pos_of_ne_zero fun h0 ↦ hr (Int.gcd_eq_zero_iff.mp h0).1
    · exact Nat.pos_of_ne_zero fun h0 ↦ hr (Int.gcd_eq_zero_iff.mp h0).2
  let g : ℤ := (d : ℤ)
  have hg_nz : g ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hd_pos)
  have hdvd0 : g ∣ a 0 := Int.gcd_dvd_left (a 0) (a 1)
  have hdvd1 : g ∣ a 1 := Int.gcd_dvd_right (a 0) (a 1)
  rcases hdvd0 with ⟨w0, hw0⟩
  rcases hdvd1 with ⟨w1, hw1⟩
  let w : Fin 2 → ℤ := ![w0, w1]
  have hbez : g = a 0 * Int.gcdA (a 0) (a 1) + a 1 * Int.gcdB (a 0) (a 1) :=
    Int.gcd_eq_gcd_ab (a 0) (a 1)
  have hunit : w0 * Int.gcdA (a 0) (a 1) + w1 * Int.gcdB (a 0) (a 1) = 1 := by
    apply mul_left_cancel₀ hg_nz
    calc
      g * (w0 * Int.gcdA (a 0) (a 1) + w1 * Int.gcdB (a 0) (a 1))
        = (g * w0) * Int.gcdA (a 0) (a 1) + (g * w1) * Int.gcdB (a 0) (a 1) := by ring
      _ = g * 1 := by rw [← hw0, ← hw1, ← hbez, mul_one]
  have hwnz5 : (w 0 : ZMod 5) ≠ 0 ∨ (w 1 : ZMod 5) ≠ 0 := by
    by_contra hboth
    push Not at hboth
    have hZ5 := congrArg (fun z : ℤ ↦ (z : ZMod 5)) hunit
    push_cast at hZ5
    dsimp [w] at hboth
    rw [hboth.1, hboth.2, zero_mul, zero_mul, add_zero] at hZ5
    exact (by decide : (0 : ZMod 5) ≠ 1) hZ5
  refine ⟨w, g, hg_nz, fun r ↦ ?_, hwnz5⟩
  rcases fin2_eq_6 r with rfl | rfl
  · exact hw0
  · exact hw1

/-- **Projective `ℙ^1(𝔽_5)` Generator Structure Theorem on `𝕋^6` Below `1 / 5`**:
every proper no-free-coordinate `2`-dimensional subtorus `U ⊆ (ℝ/ℤ)^6` with
`subtorusMaxLoneliness U < 1 / 5` admits a saturated `2 × 6` integer generator matrix `u` with
an integer right inverse `R_u` (`u · R_u = I_2`) such that every column of `u mod 5` is nonzero
and every pair of distinct columns of `u mod 5` has nonzero `2 × 2` determinant over `ZMod 5`. -/
theorem six_torus_below_fifth_generator_structure
    {U : Set (Fin 6 → ℝ)}
    (hdim : IsSubtorusOfDim 2 6 U)
    (hprop : IsProperSubtorus U)
    (hnofree : ¬ HasFreeCoordinate U)
    (hml : subtorusMaxLoneliness U < 1 / 5) :
    ∃ (u : Fin 2 → Fin 6 → ℤ) (R_u : Fin 6 → Fin 2 → ℤ),
      U = subtorusFromGenerators u ∧
      (∀ r s : Fin 2, (∑ j : Fin 6, u r j * R_u j s) = if r = s then 1 else 0) ∧
      (∀ j : Fin 6, ∃ r : Fin 2, (u r j : ZMod 5) ≠ 0) ∧
      (∀ j₁ j₂ : Fin 6, j₁ ≠ j₂ →
        (u 0 j₁ : ZMod 5) * (u 1 j₂ : ZMod 5) - (u 1 j₁ : ZMod 5) * (u 0 j₂ : ZMod 5) ≠ 0) := by
  rcases saturated_generators_two_six hdim hprop with ⟨u, R_u, hU_eq, hR_inv, hcol_nz⟩
  have hdim_u : IsSubtorusOfDim 2 6 (subtorusFromGenerators u) := hU_eq ▸ hdim
  have hnofree_u : ¬ HasFreeCoordinate (subtorusFromGenerators u) := hU_eq ▸ hnofree
  have hno_pt : ¬ ∃ x ∈ subtorusFromGenerators u, ∀ j : Fin 6, (1 : ℝ) / 5 ≤ distInt (x j) := by
    intro hex
    have hge : (1 : ℝ) / 5 ≤ subtorusMaxLoneliness U := by
      rw [hU_eq]
      exact (le_subtorusMaxLoneliness_iff_exists (by omega : 0 < 6) hdim_u).mpr hex
    linarith
  -- Step 1: Cauchy-Binet over `ZMod 5` gives `j_a ≠ j_b` with `det_{ZMod 5}(u · j_a, u · j_b) ≠ 0`:
  have hex_basis : ∃ j_a j_b : Fin 6,
      (u 0 j_a : ZMod 5) * (u 1 j_b : ZMod 5) - (u 1 j_a : ZMod 5) * (u 0 j_b : ZMod 5) ≠ 0 := by
    by_contra hall0
    push Not at hall0
    have h00 : (∑ j : Fin 6, (u 0 j : ZMod 5) * (R_u j 0 : ZMod 5)) = 1 := by
      have := congrArg (fun z : ℤ ↦ (z : ZMod 5)) (hR_inv 0 0); push_cast at this; simpa using this
    have h01 : (∑ j : Fin 6, (u 0 j : ZMod 5) * (R_u j 1 : ZMod 5)) = 0 := by
      have := congrArg (fun z : ℤ ↦ (z : ZMod 5)) (hR_inv 0 1); push_cast at this; simpa using this
    have h10 : (∑ j : Fin 6, (u 1 j : ZMod 5) * (R_u j 0 : ZMod 5)) = 0 := by
      have := congrArg (fun z : ℤ ↦ (z : ZMod 5)) (hR_inv 1 0); push_cast at this; simpa using this
    have h11 : (∑ j : Fin 6, (u 1 j : ZMod 5) * (R_u j 1 : ZMod 5)) = 1 := by
      have := congrArg (fun z : ℤ ↦ (z : ZMod 5)) (hR_inv 1 1); push_cast at this; simpa using this
    have hcb : (1 : ZMod 5) =
        ∑ ja : Fin 6, ∑ jb : Fin 6,
          ((u 0 ja : ZMod 5) * (u 1 jb : ZMod 5) - (u 1 ja : ZMod 5) * (u 0 jb : ZMod 5)) *
          ((R_u ja 0 : ZMod 5) * (R_u jb 1 : ZMod 5)) := by
      calc
        (1 : ZMod 5) = 1 * 1 - 0 * 0 := by ring
        _ = (∑ ja : Fin 6, (u 0 ja : ZMod 5) * (R_u ja 0 : ZMod 5)) *
            (∑ jb : Fin 6, (u 1 jb : ZMod 5) * (R_u jb 1 : ZMod 5)) -
            (∑ ja : Fin 6, (u 1 ja : ZMod 5) * (R_u ja 0 : ZMod 5)) *
            (∑ jb : Fin 6, (u 0 jb : ZMod 5) * (R_u jb 1 : ZMod 5)) := by
              rw [h00, h11, h10, h01]
        _ = _ := by
              simp_rw [Finset.sum_mul]
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun ja _ ↦ ?_
              simp_rw [Finset.mul_sum]
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun jb _ ↦ by ring
    simp_rw [hall0, zero_mul, Finset.sum_const_zero] at hcb
    exact one_ne_zero hcb
  rcases hex_basis with ⟨j_a, j_b, hdet_ab⟩
  have hne_ab : j_a ≠ j_b := by
    intro heq; subst heq; ring_nf at hdet_ab; exact hdet_ab rfl
  rcases perm_two_to_front_6 hne_ab with ⟨e₀, he₀0, he₀1⟩
  let d_ab : ZMod 5 :=
    (u 0 j_a : ZMod 5) * (u 1 j_b : ZMod 5) - (u 1 j_a : ZMod 5) * (u 0 j_b : ZMod 5)
  let A_inv : Fin 2 → Fin 2 → ZMod 5 :=
    ![![(u 1 j_b : ZMod 5) * d_ab⁻¹, -(u 0 j_b : ZMod 5) * d_ab⁻¹],
      ![-(u 1 j_a : ZMod 5) * d_ab⁻¹, (u 0 j_a : ZMod 5) * d_ab⁻¹]]
  let M_base : Fin 2 → Fin 6 → ZMod 5 := fun r k ↦
    A_inv r 0 * (u 0 (e₀ k) : ZMod 5) + A_inv r 1 * (u 1 (e₀ k) : ZMod 5)
  have hMb0 : M_base 0 0 = 1 ∧ M_base 1 0 = 0 := by
    dsimp [M_base, A_inv]; rw [he₀0]
    constructor
    · calc (u 1 j_b : ZMod 5) * d_ab⁻¹ * (u 0 j_a : ZMod 5) +
            -(u 0 j_b : ZMod 5) * d_ab⁻¹ * (u 1 j_a : ZMod 5) = d_ab * d_ab⁻¹ := by
              dsimp [d_ab]; ring
        _ = 1 := mul_inv_cancel₀ hdet_ab
    · ring
  have hMb1 : M_base 0 1 = 0 ∧ M_base 1 1 = 1 := by
    dsimp [M_base, A_inv]; rw [he₀1]
    constructor
    · ring
    · calc -(u 1 j_a : ZMod 5) * d_ab⁻¹ * (u 0 j_b : ZMod 5) +
            (u 0 j_a : ZMod 5) * d_ab⁻¹ * (u 1 j_b : ZMod 5) = d_ab * d_ab⁻¹ := by
              dsimp [d_ab]; ring
        _ = 1 := mul_inv_cancel₀ hdet_ab
  have hA_recover : ∀ (k : Fin 6) (r : Fin 2),
      (u r (e₀ k) : ZMod 5) =
        M_base 0 k * (u r j_a : ZMod 5) + M_base 1 k * (u r j_b : ZMod 5) := by
    intro k r
    dsimp [M_base, A_inv]
    rcases fin2_eq_6 r with rfl | rfl <;>
      (calc (u _ (e₀ k) : ZMod 5) = ((u _ (e₀ k) : ZMod 5) * d_ab) * d_ab⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ hdet_ab, mul_one]
         _ = _ := by dsimp [d_ab]; ring)
  have hA_det_mul : ∀ (v10 v11 v20 v21 : ZMod 5),
      (A_inv 0 0 * v10 + A_inv 0 1 * v11) * (A_inv 1 0 * v20 + A_inv 1 1 * v21) -
      (A_inv 1 0 * v10 + A_inv 1 1 * v11) * (A_inv 0 0 * v20 + A_inv 0 1 * v21) =
      d_ab⁻¹ * (v10 * v21 - v11 * v20) := by
    intro v10 v11 v20 v21
    dsimp [A_inv]
    calc
      _ = (d_ab * d_ab⁻¹) * d_ab⁻¹ * (v10 * v21 - v11 * v20) := by dsimp [d_ab]; ring
      _ = d_ab⁻¹ * (v10 * v21 - v11 * v20) := by rw [mul_inv_cancel₀ hdet_ab, one_mul]
  have hMb_zero_iff : ∀ k : Fin 6,
      (M_base 0 k = 0 ∧ M_base 1 k = 0) ↔
        ((u 0 (e₀ k) : ZMod 5) = 0 ∧ (u 1 (e₀ k) : ZMod 5) = 0) := by
    intro k
    constructor
    · rintro ⟨h0, h1⟩; rw [hA_recover k 0, hA_recover k 1, h0, h1]; simp
    · rintro ⟨h0, h1⟩; dsimp [M_base]; rw [h0, h1]; simp
  have hcoloop_contra : ∀ (v : Fin 2 → ZMod 5) (k_star : Fin 6),
      (v 0 ≠ 0 ∨ v 1 ≠ 0) →
      (∀ k : Fin 6, k ≠ k_star → v 0 * M_base 0 k + v 1 * M_base 1 k = 0) → False := by
    intro v k_star hv_nz hv_zero
    let vU : Fin 2 → ZMod 5 := fun r ↦ v 0 * A_inv 0 r + v 1 * A_inv 1 r
    have hdot_eq : ∀ k : Fin 6,
        vU 0 * (u 0 (e₀ k) : ZMod 5) + vU 1 * (u 1 (e₀ k) : ZMod 5) =
          v 0 * M_base 0 k + v 1 * M_base 1 k := by
      intro k; dsimp [vU, M_base]; ring
    have hv_kstar_nz : v 0 * M_base 0 k_star + v 1 * M_base 1 k_star ≠ 0 := by
      intro h0
      have hall : ∀ k : Fin 6, v 0 * M_base 0 k + v 1 * M_base 1 k = 0 := by
        intro k; by_cases hk : k = k_star
        · rwa [hk]
        · exact hv_zero k hk
      have hc0 := hall 0; rw [hMb0.1, hMb0.2, mul_one, mul_zero, add_zero] at hc0
      have hc1 := hall 1; rw [hMb1.1, hMb1.2, mul_zero, mul_one, zero_add] at hc1
      rcases hv_nz with h | h
      · exact h hc0
      · exact h hc1
    apply hno_pt
    refine exists_fifth_point_of_five_on_f5_line u R_u hR_inv hcol_nz hnofree_u
      (e₀ k_star) vU (by rw [hdot_eq]; exact hv_kstar_nz) (fun j hj ↦ ?_)
    have hne : e₀.symm j ≠ k_star := fun h ↦ hj (by rw [← h, e₀.apply_symm_apply])
    have := hv_zero (e₀.symm j) hne
    rw [← hdot_eq, e₀.apply_symm_apply] at this
    exact this
  -- Step 2: Prove every column of `u mod 5` is nonzero (`s_cnt = 0`):
  have hcol5_nz : ∀ j : Fin 6, ∃ r : Fin 2, (u r j : ZMod 5) ≠ 0 := by
    by_contra hex_zero
    push Not at hex_zero
    let P_zero : Fin 4 → Prop := fun t ↦
      M_base 0 ⟨t.1 + 2, by omega⟩ = 0 ∧ M_base 1 ⟨t.1 + 2, by omega⟩ = 0
    let S_tail0 : Finset (Fin 4) := Finset.univ.filter P_zero
    have hS_nonempty : S_tail0.Nonempty := by
      rcases hex_zero with ⟨j₀, hj₀⟩
      let k₀ := e₀.symm j₀
      have hk₀_mb : M_base 0 k₀ = 0 ∧ M_base 1 k₀ = 0 := by
        rw [hMb_zero_iff, e₀.apply_symm_apply]; exact ⟨hj₀ 0, hj₀ 1⟩
      have hk₀_ne0 : k₀ ≠ 0 := fun h ↦ by rw [h, hMb0.1] at hk₀_mb; exact one_ne_zero hk₀_mb.1
      have hk₀_ne1 : k₀ ≠ 1 := fun h ↦ by rw [h, hMb1.2] at hk₀_mb; exact one_ne_zero hk₀_mb.2
      have hk₀_ge2 : 2 ≤ k₀.1 := by
        have h0v : k₀.1 ≠ 0 := fun h ↦ hk₀_ne0 (Fin.ext h)
        have h1v : k₀.1 ≠ 1 := fun h ↦ hk₀_ne1 (Fin.ext h)
        omega
      refine ⟨⟨k₀.1 - 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hidx : (⟨k₀.1 - 2 + 2, by omega⟩ : Fin 6) = k₀ := by ext; dsimp; omega
      simpa [P_zero, hidx] using hk₀_mb
    have hcard_bounds : 1 ≤ S_tail0.card ∧ S_tail0.card ≤ 4 :=
      ⟨Finset.card_pos.mpr hS_nonempty, le_trans (Finset.card_le_univ _) (by simp)⟩
    by_cases hcard4 : S_tail0.card = 4
    · -- `s_cnt = 4`
      have hall_tail : ∀ t : Fin 4, P_zero t := by
        have huniv : S_tail0 = Finset.univ :=
          Finset.eq_univ_of_card S_tail0 (by simpa using hcard4)
        intro t
        have : t ∈ S_tail0 := by rw [huniv]; exact Finset.mem_univ t
        exact (Finset.mem_filter.mp this).2
      refine hcoloop_contra ![1, 0] 0 (Or.inl one_ne_zero) (fun k hk ↦ ?_)
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      rw [one_mul, zero_mul, add_zero]
      fin_cases k
      · exact False.elim (hk rfl)
      · exact hMb1.1
      · exact (hall_tail 0).1
      · exact (hall_tail 1).1
      · exact (hall_tail 2).1
      · exact (hall_tail 3).1
    · by_cases hcard3 : S_tail0.card = 3
      · -- `s_cnt = 3`
        have hc_compl : (S_tail0ᶜ : Finset (Fin 4)).card = 1 := by
          rw [Finset.card_compl, Fintype.card_fin, hcard3]
        rcases Finset.card_eq_one.mp hc_compl with ⟨t_nz, hcompl_eq⟩
        have hother_zero : ∀ t : Fin 4, t ≠ t_nz → P_zero t := by
          intro t hne
          by_contra hnot
          have : t ∈ S_tail0ᶜ := Finset.mem_compl.mpr fun hm ↦ hnot (Finset.mem_filter.mp hm).2
          rw [hcompl_eq, Finset.mem_singleton] at this
          exact hne this
        let k_nz : Fin 6 := ⟨t_nz.1 + 2, by omega⟩
        by_cases hr0 : M_base 0 k_nz = 0
        · refine hcoloop_contra ![1, 0] 0 (Or.inl one_ne_zero) (fun k hk ↦ ?_)
          have htail : ∀ t : Fin 4, M_base 0 ⟨t.1 + 2, by omega⟩ = 0 := by
            intro t; by_cases h : t = t_nz
            · subst h; exact hr0
            · exact (hother_zero t h).1
          dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          rw [one_mul, zero_mul, add_zero]
          fin_cases k
          · exact False.elim (hk rfl)
          · exact hMb1.1
          · exact htail 0
          · exact htail 1
          · exact htail 2
          · exact htail 3
        · by_cases hr1 : M_base 1 k_nz = 0
          · refine hcoloop_contra ![0, 1] 1 (Or.inr one_ne_zero) (fun k hk ↦ ?_)
            have htail : ∀ t : Fin 4, M_base 1 ⟨t.1 + 2, by omega⟩ = 0 := by
              intro t; by_cases h : t = t_nz
              · subst h; exact hr1
              · exact (hother_zero t h).2
            dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
            rw [zero_mul, one_mul, zero_add]
            fin_cases k
            · exact hMb0.2
            · exact False.elim (hk rfl)
            · exact htail 0
            · exact htail 1
            · exact htail 2
            · exact htail 3
          · let zIdx : Fin 3 → Fin 6 := fun d ↦ ⟨(t_nz.succAbove d).1 + 2, by omega⟩
            have hz_div5 : ∀ d : Fin 3, ∀ r : Fin 2, ∃ a : ℤ, u r (e₀ (zIdx d)) = 5 * a := by
              intro d r
              have hmb0 := hother_zero (t_nz.succAbove d) (Fin.succAbove_ne t_nz d)
              have hu0 := (hMb_zero_iff (zIdx d)).mp hmb0
              have hr_z : (u r (e₀ (zIdx d)) : ZMod 5) = 0 := by
                rcases fin2_eq_6 r with rfl | rfl; exact hu0.1; exact hu0.2
              exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp hr_z
            choose aMat haMat using hz_div5
            have ha_nz : ∀ d : Fin 3, ∃ r : Fin 2, aMat d r ≠ 0 := by
              intro d; rcases hcol_nz (e₀ (zIdx d)) with ⟨r, hr⟩
              exact ⟨r, fun h0 ↦ hr (by rw [haMat d r, h0, mul_zero])⟩
            rcases exists_linear_comb_all_nonzero (fun r d ↦ aMat d r) ha_nz with ⟨c, hc_nz⟩
            let V : Fin 3 → ℤ := fun d ↦ ∑ r : Fin 2, c r * aMat d r
            rcases lonely_runner_three_nat
                (Int.natAbs_pos.mpr (hc_nz 0))
                (Int.natAbs_pos.mpr (hc_nz 1))
                (Int.natAbs_pos.mpr (hc_nz 2)) with ⟨t₀, ht0, ht1, ht2⟩
            let θ₀ : Fin 2 → ℝ := fun r ↦ t₀ * (c r : ℝ) / 5
            let ψ : Fin 2 → ℝ := ![∑ r : Fin 2, θ₀ r * (u r j_a : ℝ),
              ∑ r : Fin 2, θ₀ r * (u r j_b : ℝ)]
            let β₀ : ℝ := ∑ r : Fin 2, θ₀ r * (u r (e₀ k_nz) : ℝ)
            rcases exists_f5_shift_s3_2d ψ β₀ ![M_base 0 k_nz, M_base 1 k_nz]
                (fun a ↦ by rcases fin2_eq_6 a with rfl | rfl; exact hr0; exact hr1) with
              ⟨y, hy_ab, hy_knz⟩
            rcases lift_basis_zmod5_to_int (fun r a ↦ if a = 0 then u r j_a else u r j_b)
                (by simpa using hdet_ab) y with ⟨z, hz_lift⟩
            let θ : Fin 2 → ℝ := fun r ↦ ((1 : ℕ) : ℝ) * θ₀ r + (z r : ℝ) / 5
            have h10 : (1 : Fin 2) ≠ 0 := by decide
            have hl0 := hz_lift 0; simp only [↓reduceIte] at hl0
            have hl1 := hz_lift 1; simp only [h10, ↓reduceIte] at hl1
            have htail : ∀ t : Fin 4,
                (1 : ℝ) / 5 ≤ distInt (∑ r : Fin 2, θ r * (u r (e₀ ⟨t.1 + 2, by omega⟩) : ℝ)) := by
              intro t
              by_cases htt : t = t_nz
              · subst htt
                let S : ZMod 5 := M_base 0 k_nz * y 0 + M_base 1 k_nz * y 1
                have hmod : (((z 0 * u 0 (e₀ k_nz) + z 1 * u 1 (e₀ k_nz) : ℤ)) : ZMod 5) = S := by
                  push_cast
                  rw [hA_recover k_nz 0, hA_recover k_nz 1]
                  push_cast at hl0 hl1
                  calc
                    (z 0 : ZMod 5) * (M_base 0 k_nz * (u 0 j_a : ZMod 5) + M_base 1 k_nz * (u 0 j_b : ZMod 5)) +
                      (z 1 : ZMod 5) * (M_base 0 k_nz * (u 1 j_a : ZMod 5) + M_base 1 k_nz * (u 1 j_b : ZMod 5))
                      = M_base 0 k_nz * ((z 0 : ZMod 5) * (u 0 j_a : ZMod 5) + (z 1 : ZMod 5) * (u 1 j_a : ZMod 5)) +
                        M_base 1 k_nz * ((z 0 : ZMod 5) * (u 0 j_b : ZMod 5) + (z 1 : ZMod 5) * (u 1 j_b : ZMod 5)) := by
                          ring
                    _ = S := by rw [hl0, hl1]
                change (1 : ℝ) / 5 ≤ distInt (∑ r : Fin 2, θ r * (u r (e₀ k_nz) : ℝ))
                rw [distInt_zmod5_linear_shift_6 θ₀ 1 (fun r ↦ u r (e₀ k_nz)) z S hmod]
                simpa [S, β₀, Fin.sum_univ_two] using hy_knz
              · rcases Fin.exists_succAbove_eq htt with ⟨d, rfl⟩
                change (1 : ℝ) / 5 ≤ distInt (∑ r : Fin 2, θ r * (u r (e₀ (zIdx d)) : ℝ))
                have hmod : (((z 0 * u 0 (e₀ (zIdx d)) + z 1 * u 1 (e₀ (zIdx d)) : ℤ)) : ZMod 5) = 0 := by
                  rw [haMat d 0, haMat d 1]; push_cast
                  have h50 : (5 : ZMod 5) = 0 := rfl
                  rw [h50]; ring
                rw [distInt_zmod5_linear_shift_6 θ₀ 1 (fun r ↦ u r (e₀ (zIdx d))) z 0 hmod]
                have hsumV : ((1 : ℕ) : ℝ) * (∑ r : Fin 2, θ₀ r * (u r (e₀ (zIdx d)) : ℝ)) +
                    ((0 : ZMod 5).val : ℝ) / 5 = t₀ * (V d : ℝ) := by
                  have h0val : ((0 : ZMod 5).val : ℝ) / 5 = 0 := by dsimp [ZMod.val]; norm_num
                  rw [h0val, add_zero]
                  dsimp [θ₀, V]
                  rw [Fin.sum_univ_two, Fin.sum_univ_two, haMat d 0, haMat d 1]
                  push_cast; ring
                rw [hsumV, distInt_mul_int_eq_natAbs_6]
                rcases fin3_eq_6 d with rfl | rfl | rfl
                · exact le_trans (by norm_num) ht0
                · exact le_trans (by norm_num) ht1
                · exact le_trans (by norm_num) ht2
            apply hno_pt
            refine ⟨fun j ↦ ∑ r : Fin 2, θ r * (u r j : ℝ), ⟨θ, 0, fun j ↦ by simp⟩, fun j ↦ ?_⟩
            obtain ⟨k, rfl⟩ : ∃ k : Fin 6, e₀ k = j := ⟨e₀.symm j, e₀.apply_symm_apply j⟩
            dsimp only
            rcases fin6_eq_6 k with rfl | rfl | rfl | rfl | rfl | rfl
            · rw [he₀0, distInt_zmod5_linear_shift_6 θ₀ 1 (fun r ↦ u r j_a) z (y 0) hl0]
              simpa [ψ] using hy_ab 0
            · rw [he₀1, distInt_zmod5_linear_shift_6 θ₀ 1 (fun r ↦ u r j_b) z (y 1) hl1]
              simpa [ψ] using hy_ab 1
            · exact htail 0
            · exact htail 1
            · exact htail 2
            · exact htail 3
      · by_cases hcard2 : S_tail0.card = 2
        · -- `s_cnt = 2`
          rcases exists_perm_card2_fin4 P_zero hcard2 with ⟨στ, hz0, hz1, hnz2, hnz3⟩
          let kz : Fin 2 → Fin 6 := fun d ↦ ⟨(στ ⟨d.1, by omega⟩).1 + 2, by omega⟩
          let knz : Fin 4 → Fin 6 := fun j ↦
            match j.1 with
            | 0 => 0
            | 1 => 1
            | 2 => ⟨(στ 2).1 + 2, by omega⟩
            | _ => ⟨(στ 3).1 + 2, by omega⟩
          have hc2_nz : M_base 0 (knz 2) ≠ 0 ∨ M_base 1 (knz 2) ≠ 0 := by
            by_cases h0 : M_base 0 (knz 2) = 0
            · exact Or.inr fun h1 ↦ hnz2 ⟨h0, h1⟩
            · exact Or.inl h0
          have hc3_nz : M_base 0 (knz 3) ≠ 0 ∨ M_base 1 (knz 3) ≠ 0 := by
            by_cases h0 : M_base 0 (knz 3) = 0
            · exact Or.inr fun h1 ↦ hnz3 ⟨h0, h1⟩
            · exact Or.inl h0
          rcases four_col_dispatch_zmod5 (M_base 0 (knz 2), M_base 1 (knz 2))
              (M_base 0 (knz 3), M_base 1 (knz 3)) hc2_nz hc3_nz with
            ⟨v, i_star, hv_nz, hv_rest4⟩ | ⟨e_b, R2, hdet2, hcomb2, hrow2, hcol2⟩
          · -- Coloop on `knz i_star`: vanishes on `knz j` (`j ≠ i_star`) AND on `kz 0, kz 1`!
            refine hcoloop_contra v (knz i_star) hv_nz (fun k hk ↦ ?_)
            by_cases hk2 : k.1 < 2
            · have hk01 : k = 0 ∨ k = 1 := by
                interval_cases hm : k.1
                · exact Or.inl (Fin.ext hm)
                · exact Or.inr (Fin.ext hm)
              rcases hk01 with rfl | rfl
              · have hne4 : (0 : Fin 4) ≠ i_star := fun h ↦ hk (by rw [← h]; rfl)
                simpa [mkCanonM4, hMb0.1, hMb0.2] using hv_rest4 0 hne4
              · have hne4 : (1 : Fin 4) ≠ i_star := fun h ↦ hk (by rw [← h]; rfl)
                simpa [mkCanonM4, hMb1.1, hMb1.2] using hv_rest4 1 hne4
            · let t4 : Fin 4 := ⟨k.1 - 2, by omega⟩
              have hkt : (⟨t4.1 + 2, by omega⟩ : Fin 6) = k := by ext; dsimp [t4]; omega
              obtain ⟨s4, hts⟩ : ∃ s4 : Fin 4, στ s4 = t4 :=
                ⟨στ.symm t4, στ.apply_symm_apply t4⟩
              rcases fin4_eq_6 s4 with rfl | rfl | rfl | rfl
              · have hp : P_zero t4 := hts ▸ hz0
                rw [← hkt, hp.1, hp.2]; ring
              · have hp : P_zero t4 := hts ▸ hz1
                rw [← hkt, hp.1, hp.2]; ring
              · have hknz2 : knz 2 = k := Fin.ext (by
                  have h := congrArg Fin.val hts
                  change (στ 2).1 + 2 = k.1; rw [h]; dsimp [t4]; omega)
                have hne4 : (2 : Fin 4) ≠ i_star := fun h ↦ hk (by rw [← hknz2, h])
                simpa [mkCanonM4, hknz2] using hv_rest4 2 hne4
              · have hknz3 : knz 3 = k := Fin.ext (by
                  have h := congrArg Fin.val hts
                  change (στ 3).1 + 2 = k.1; rw [h]; dsimp [t4]; omega)
                have hne4 : (3 : Fin 4) ≠ i_star := fun h ↦ hk (by rw [← hknz3, h])
                simpa [mkCanonM4, hknz3] using hv_rest4 3 hne4
          · -- `s_cnt = 2` basis branch: `lonely_runner_two_nat` + `exists_f5_shift_s2_2d`!
            have hz_div5 : ∀ d : Fin 2, ∀ r : Fin 2, ∃ a : ℤ, u r (e₀ (kz d)) = 5 * a := by
              intro d r
              have hmb0 : P_zero (στ ⟨d.1, by omega⟩) := by
                rcases fin2_eq_6 d with rfl | rfl; exact hz0; exact hz1
              have hu0 := (hMb_zero_iff (kz d)).mp hmb0
              have hr_z : (u r (e₀ (kz d)) : ZMod 5) = 0 := by
                rcases fin2_eq_6 r with rfl | rfl; exact hu0.1; exact hu0.2
              exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp hr_z
            choose aMat haMat using hz_div5
            have ha_nz : ∀ d : Fin 2, ∃ r : Fin 2, aMat d r ≠ 0 := by
              intro d; rcases hcol_nz (e₀ (kz d)) with ⟨r, hr⟩
              exact ⟨r, fun h0 ↦ hr (by rw [haMat d r, h0, mul_zero])⟩
            rcases exists_linear_comb_all_nonzero (fun r d ↦ aMat d r) ha_nz with ⟨c, hc_nz⟩
            let V : Fin 2 → ℤ := fun d ↦ ∑ r : Fin 2, c r * aMat d r
            rcases lonely_runner_two_nat
                (Int.natAbs_pos.mpr (hc_nz 0))
                (Int.natAbs_pos.mpr (hc_nz 1)) with ⟨t₀, ht0, ht1⟩
            let θ₀ : Fin 2 → ℝ := fun r ↦ t₀ * (c r : ℝ) / 5
            let M4 : Fin 2 → Fin 4 → ZMod 5 := fun r j ↦ M_base r (knz j)
            have hM4_eq : M4 = mkCanonM4 (M_base 0 (knz 2), M_base 1 (knz 2))
                (M_base 0 (knz 3), M_base 1 (knz 3)) := by
              ext r j
              fin_cases j <;> rcases fin2_eq_6 r with rfl | rfl <;>
                simp [M4, mkCanonM4, knz, hMb0.1, hMb0.2, hMb1.1, hMb1.2]
            rw [← hM4_eq] at hdet2 hcomb2
            let j0 : Fin 6 := e₀ (knz (e_b 0))
            let j1 : Fin 6 := e₀ (knz (e_b 1))
            let jr : Fin 2 → Fin 6 := fun t ↦ e₀ (knz (e_b ⟨t.1 + 2, by omega⟩))
            have hdet_j01 :
                (u 0 j0 : ZMod 5) * (u 1 j1 : ZMod 5) -
                  (u 1 j0 : ZMod 5) * (u 0 j1 : ZMod 5) ≠ 0 := by
              intro h0
              have hm := hA_det_mul (u 0 j0) (u 1 j0) (u 0 j1) (u 1 j1)
              dsimp [j0, j1] at h0 hm
              change M4 0 (e_b 0) * M4 1 (e_b 1) - M4 1 (e_b 0) * M4 0 (e_b 1) = _ at hm
              rw [h0, mul_zero] at hm
              exact hdet2 hm
            have hu_comb : ∀ (t : Fin 2) (r : Fin 2),
                (u r (jr t) : ZMod 5) =
                  R2 t 0 * (u r j0 : ZMod 5) + R2 t 1 * (u r j1 : ZMod 5) := by
              intro t r
              dsimp [jr, j0, j1]
              rw [hA_recover _ r, hA_recover _ r, hA_recover _ r]
              have hc0 := hcomb2 t 0; dsimp [M4] at hc0
              have hc1 := hcomb2 t 1; dsimp [M4] at hc1
              rw [hc0, hc1]; ring
            let ψ : Fin 2 → ℝ := fun a ↦
              if a = 0 then ∑ r : Fin 2, θ₀ r * (u r j0 : ℝ)
              else ∑ r : Fin 2, θ₀ r * (u r j1 : ℝ)
            let β : Fin 2 → ℝ := fun i ↦ ∑ r : Fin 2, θ₀ r * (u r (jr i) : ℝ)
            rcases exists_f5_shift_s2_2d ψ β R2 hrow2 hcol2 with ⟨y, hy_ab, hy_r⟩
            rcases lift_basis_zmod5_to_int (fun r a ↦ if a = 0 then u r j0 else u r j1)
                (by simpa using hdet_j01) y with ⟨z, hz_lift⟩
            let θ : Fin 2 → ℝ := fun r ↦ ((1 : ℕ) : ℝ) * θ₀ r + (z r : ℝ) / 5
            have h10 : (1 : Fin 2) ≠ 0 := by decide
            have hl0 := hz_lift 0; simp only [↓reduceIte] at hl0
            have hl1 := hz_lift 1; simp only [h10, ↓reduceIte] at hl1
            have hknz_dist : ∀ q : Fin 4,
                (1 : ℝ) / 5 ≤ distInt (∑ r : Fin 2, θ r * (u r (e₀ (knz q)) : ℝ)) := by
              intro q
              obtain ⟨qb, rfl⟩ : ∃ qb : Fin 4, e_b qb = q :=
                ⟨e_b.symm q, e_b.apply_symm_apply q⟩
              rcases fin4_eq_6 qb with rfl | rfl | rfl | rfl
              · change (1 : ℝ) / 5 ≤ distInt (∑ r : Fin 2, θ r * (u r j0 : ℝ))
                rw [distInt_zmod5_linear_shift_6 θ₀ 1 (fun r ↦ u r j0) z (y 0) hl0]
                simpa [ψ] using hy_ab 0
              · change (1 : ℝ) / 5 ≤ distInt (∑ r : Fin 2, θ r * (u r j1 : ℝ))
                rw [distInt_zmod5_linear_shift_6 θ₀ 1 (fun r ↦ u r j1) z (y 1) hl1]
                simpa [ψ, h10] using hy_ab 1
              · change (1 : ℝ) / 5 ≤ distInt (∑ r : Fin 2, θ r * (u r (jr 0) : ℝ))
                let S : ZMod 5 := R2 0 0 * y 0 + R2 0 1 * y 1
                have hmod : (((z 0 * u 0 (jr 0) + z 1 * u 1 (jr 0) : ℤ)) : ZMod 5) = S := by
                  push_cast; rw [hu_comb 0 0, hu_comb 0 1]; push_cast at hl0 hl1
                  calc _ = R2 0 0 * ((z 0 : ZMod 5) * u 0 j0 + (z 1 : ZMod 5) * u 1 j0) +
                           R2 0 1 * ((z 0 : ZMod 5) * u 0 j1 + (z 1 : ZMod 5) * u 1 j1) := by ring
                    _ = S := by rw [hl0, hl1]
                rw [distInt_zmod5_linear_shift_6 θ₀ 1 (fun r ↦ u r (jr 0)) z S hmod]
                simpa [S, β, Fin.sum_univ_two] using hy_r 0
              · change (1 : ℝ) / 5 ≤ distInt (∑ r : Fin 2, θ r * (u r (jr 1) : ℝ))
                let S : ZMod 5 := R2 1 0 * y 0 + R2 1 1 * y 1
                have hmod : (((z 0 * u 0 (jr 1) + z 1 * u 1 (jr 1) : ℤ)) : ZMod 5) = S := by
                  push_cast; rw [hu_comb 1 0, hu_comb 1 1]; push_cast at hl0 hl1
                  calc _ = R2 1 0 * ((z 0 : ZMod 5) * u 0 j0 + (z 1 : ZMod 5) * u 1 j0) +
                           R2 1 1 * ((z 0 : ZMod 5) * u 0 j1 + (z 1 : ZMod 5) * u 1 j1) := by ring
                    _ = S := by rw [hl0, hl1]
                rw [distInt_zmod5_linear_shift_6 θ₀ 1 (fun r ↦ u r (jr 1)) z S hmod]
                simpa [S, β, Fin.sum_univ_two] using hy_r 1
            have hkz_dist : ∀ d : Fin 2,
                (1 : ℝ) / 5 ≤ distInt (∑ r : Fin 2, θ r * (u r (e₀ (kz d)) : ℝ)) := by
              intro d
              have hmod : (((z 0 * u 0 (e₀ (kz d)) + z 1 * u 1 (e₀ (kz d)) : ℤ)) : ZMod 5) = 0 := by
                rw [haMat d 0, haMat d 1]; push_cast
                have h50 : (5 : ZMod 5) = 0 := rfl
                rw [h50]; ring
              rw [distInt_zmod5_linear_shift_6 θ₀ 1 (fun r ↦ u r (e₀ (kz d))) z 0 hmod]
              have hsumV : ((1 : ℕ) : ℝ) * (∑ r : Fin 2, θ₀ r * (u r (e₀ (kz d)) : ℝ)) +
                  ((0 : ZMod 5).val : ℝ) / 5 = t₀ * (V d : ℝ) := by
                have h0val : ((0 : ZMod 5).val : ℝ) / 5 = 0 := by dsimp [ZMod.val]; norm_num
                rw [h0val, add_zero]
                dsimp [θ₀, V]
                rw [Fin.sum_univ_two, Fin.sum_univ_two, haMat d 0, haMat d 1]
                push_cast; ring
              rw [hsumV, distInt_mul_int_eq_natAbs_6]
              rcases fin2_eq_6 d with rfl | rfl
              · exact le_trans (by norm_num) ht0
              · exact le_trans (by norm_num) ht1
            apply hno_pt
            refine ⟨fun j ↦ ∑ r : Fin 2, θ r * (u r j : ℝ), ⟨θ, 0, fun j ↦ by simp⟩, fun j ↦ ?_⟩
            obtain ⟨k, rfl⟩ : ∃ k : Fin 6, e₀ k = j := ⟨e₀.symm j, e₀.apply_symm_apply j⟩
            dsimp only
            by_cases hk2 : k.1 < 2
            · have hk01 : k = 0 ∨ k = 1 := by
                interval_cases hm : k.1
                · exact Or.inl (Fin.ext hm)
                · exact Or.inr (Fin.ext hm)
              rcases hk01 with rfl | rfl
              · exact hknz_dist 0
              · exact hknz_dist 1
            · let t4 : Fin 4 := ⟨k.1 - 2, by omega⟩
              have hkt : (⟨t4.1 + 2, by omega⟩ : Fin 6) = k := by ext; dsimp [t4]; omega
              obtain ⟨s4, hts⟩ : ∃ s4 : Fin 4, στ s4 = t4 :=
                ⟨στ.symm t4, στ.apply_symm_apply t4⟩
              rcases fin4_eq_6 s4 with rfl | rfl | rfl | rfl
              · have hkz0 : kz 0 = k := Fin.ext (by
                  have h := congrArg Fin.val hts
                  change (στ 0).1 + 2 = k.1; rw [h]; dsimp [t4]; omega)
                rw [← hkz0]; exact hkz_dist 0
              · have hkz1 : kz 1 = k := Fin.ext (by
                  have h := congrArg Fin.val hts
                  change (στ 1).1 + 2 = k.1; rw [h]; dsimp [t4]; omega)
                rw [← hkz1]; exact hkz_dist 1
              · have hknz2 : knz 2 = k := Fin.ext (by
                  have h := congrArg Fin.val hts
                  change (στ 2).1 + 2 = k.1; rw [h]; dsimp [t4]; omega)
                rw [← hknz2]; exact hknz_dist 2
              · have hknz3 : knz 3 = k := Fin.ext (by
                  have h := congrArg Fin.val hts
                  change (στ 3).1 + 2 = k.1; rw [h]; dsimp [t4]; omega)
                rw [← hknz3]; exact hknz_dist 3
        · -- `s_cnt = 1`!
          have hcard1 : S_tail0.card = 1 := by omega
          rcases Finset.card_eq_one.mp hcard1 with ⟨t_z, hSz_eq⟩
          have htz_mem : t_z ∈ S_tail0 := by
            rw [hSz_eq]; exact Finset.mem_singleton_self _
          have htz_zero : P_zero t_z := (Finset.mem_filter.mp htz_mem).2
          have hother_nz : ∀ t : Fin 4, t ≠ t_z → ¬ P_zero t := by
            intro t hne hp
            have : t ∈ S_tail0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
            rw [hSz_eq, Finset.mem_singleton] at this
            exact hne this
          let k_z : Fin 6 := ⟨t_z.1 + 2, by omega⟩
          let j_z : Fin 6 := e₀ k_z
          have hjz_div5 : ∀ r : Fin 2, ∃ a : ℤ, u r j_z = 5 * a := by
            intro r
            have hu0 := (hMb_zero_iff k_z).mp htz_zero
            have hr_z : (u r j_z : ZMod 5) = 0 := by
              rcases fin2_eq_6 r with rfl | rfl; exact hu0.1; exact hu0.2
            exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp hr_z
          choose a0 ha0 using hjz_div5
          have ha0_nz : ∃ r : Fin 2, a0 r ≠ 0 := by
            rcases hcol_nz j_z with ⟨r, hr⟩
            exact ⟨r, fun h0 ↦ hr (by rw [ha0 r, h0, mul_zero])⟩
          rcases primitive_dir_of_nonzero_pair a0 ha0_nz with ⟨w_prim, g_prim, hg_nz, ha0_eq, hw5_nz⟩
          let wM : Fin 2 → ZMod 5 := fun r ↦
            A_inv r 0 * (w_prim 0 : ZMod 5) + A_inv r 1 * (w_prim 1 : ZMod 5)
          have hwM_nz : wM 0 ≠ 0 ∨ wM 1 ≠ 0 := by
            by_contra hboth; push Not at hboth
            have hrec : ∀ r : Fin 2,
                (w_prim r : ZMod 5) = wM 0 * (u r j_a : ZMod 5) + wM 1 * (u r j_b : ZMod 5) := by
              intro r; dsimp [wM, A_inv]
              rcases fin2_eq_6 r with rfl | rfl <;>
                (calc (w_prim _ : ZMod 5) = ((w_prim _ : ZMod 5) * d_ab) * d_ab⁻¹ := by
                        rw [mul_assoc, mul_inv_cancel₀ hdet_ab, mul_one]
                   _ = _ := by dsimp [d_ab]; ring)
            have h0 := hrec 0; rw [hboth.1, hboth.2] at h0; simp at h0
            have h1 := hrec 1; rw [hboth.1, hboth.2] at h1; simp at h1
            rcases hw5_nz with h | h
            · exact h h0
            · exact h h1
          let knz5 : Fin 5 → Fin 6 := fun j ↦
            match j.1 with
            | 0 => 0
            | 1 => 1
            | 2 => ⟨(t_z.succAbove 0).1 + 2, by omega⟩
            | 3 => ⟨(t_z.succAbove 1).1 + 2, by omega⟩
            | _ => ⟨(t_z.succAbove 2).1 + 2, by omega⟩
          let M5 : Fin 2 → Fin 5 → ZMod 5 := fun r j ↦ M_base r (knz5 j)
          have hM5_0 : M5 0 0 = 1 ∧ M5 1 0 = 0 := hMb0
          have hM5_1 : M5 0 1 = 0 ∧ M5 1 1 = 1 := hMb1
          have hM5_nz : ∀ t : Fin 3, M5 0 ⟨t.1 + 2, by omega⟩ ≠ 0 ∨ M5 1 ⟨t.1 + 2, by omega⟩ ≠ 0 := by
            intro t
            have hidx : knz5 ⟨t.1 + 2, by omega⟩ = ⟨(t_z.succAbove t).1 + 2, by omega⟩ := by
              rcases fin3_eq_6 t with rfl | rfl | rfl <;> rfl
            have hnp := hother_nz (t_z.succAbove t) (Fin.succAbove_ne t_z t)
            dsimp [M5]; rw [hidx]
            by_cases h0 : M_base 0 ⟨(t_z.succAbove t).1 + 2, by omega⟩ = 0
            · exact Or.inr fun h1 ↦ hnp ⟨h0, h1⟩
            · exact Or.inl h0
          rcases five_col_dispatch_zmod5 M5 wM hM5_0 hM5_1 hM5_nz hwM_nz with
            ⟨v, i_star, hv_nz, hv_rest5⟩ | ⟨e5, R3, hdet5, hnot_onl5, hcomb5, hR3_ss⟩
          · -- Coloop on `knz5 i_star`!
            refine hcoloop_contra v (knz5 i_star) hv_nz (fun k hk ↦ ?_)
            by_cases hk_kz : k = k_z
            · subst hk_kz; rw [htz_zero.1, htz_zero.2]; ring
            · by_cases hk2 : k.1 < 2
              · have hk01 : k = 0 ∨ k = 1 := by
                  interval_cases hm : k.1
                  · exact Or.inl (Fin.ext hm)
                  · exact Or.inr (Fin.ext hm)
                rcases hk01 with rfl | rfl
                · have hne5 : (0 : Fin 5) ≠ i_star := fun h ↦ hk (by rw [← h]; rfl)
                  simpa [M5, knz5] using hv_rest5 0 hne5
                · have hne5 : (1 : Fin 5) ≠ i_star := fun h ↦ hk (by rw [← h]; rfl)
                  simpa [M5, knz5] using hv_rest5 1 hne5
              · let t4 : Fin 4 := ⟨k.1 - 2, by omega⟩
                have hne_tz : t4 ≠ t_z := by
                  intro h
                  apply hk_kz
                  ext; have hv := congrArg Fin.val h; dsimp [t4, k_z] at hv ⊢; omega
                rcases Fin.exists_succAbove_eq hne_tz with ⟨d, hd⟩
                rcases fin3_eq_6 d with rfl | rfl | rfl
                · have hkj : knz5 2 = k := Fin.ext (by
                    have hv := congrArg Fin.val hd
                    change (t_z.succAbove 0).1 + 2 = k.1; rw [hv]; dsimp [t4]; omega)
                  have hne5 : (2 : Fin 5) ≠ i_star := fun h ↦ hk (by rw [← hkj, h])
                  simpa [M5, hkj] using hv_rest5 2 hne5
                · have hkj : knz5 3 = k := Fin.ext (by
                    have hv := congrArg Fin.val hd
                    change (t_z.succAbove 1).1 + 2 = k.1; rw [hv]; dsimp [t4]; omega)
                  have hne5 : (3 : Fin 5) ≠ i_star := fun h ↦ hk (by rw [← hkj, h])
                  simpa [M5, hkj] using hv_rest5 3 hne5
                · have hkj : knz5 4 = k := Fin.ext (by
                    have hv := congrArg Fin.val hd
                    change (t_z.succAbove 2).1 + 2 = k.1; rw [hv]; dsimp [t4]; omega)
                  have hne5 : (4 : Fin 5) ≠ i_star := fun h ↦ hk (by rw [← hkj, h])
                  simpa [M5, hkj] using hv_rest5 4 hne5
          · -- Shift-scale basis branch (`s_cnt = 1`)!
            let j0 : Fin 6 := e₀ (knz5 (e5 0))
            let j1 : Fin 6 := e₀ (knz5 (e5 1))
            let jr : Fin 3 → Fin 6 := fun t ↦ e₀ (knz5 (e5 ⟨t.1 + 2, by omega⟩))
            have hdet_j01 :
                (u 0 j0 : ZMod 5) * (u 1 j1 : ZMod 5) -
                  (u 1 j0 : ZMod 5) * (u 0 j1 : ZMod 5) ≠ 0 := by
              intro h0
              have hm := hA_det_mul (u 0 j0) (u 1 j0) (u 0 j1) (u 1 j1)
              change M5 0 (e5 0) * M5 1 (e5 1) - M5 1 (e5 0) * M5 0 (e5 1) = _ at hm
              rw [h0, mul_zero] at hm
              exact hdet5 hm
            have hdet_j1_w5 :
                (u 0 j1 : ZMod 5) * (w_prim 1 : ZMod 5) -
                  (u 1 j1 : ZMod 5) * (w_prim 0 : ZMod 5) ≠ 0 := by
              intro h0
              have hm := hA_det_mul (u 0 j1) (u 1 j1) (w_prim 0) (w_prim 1)
              change M5 0 (e5 1) * wM 1 - M5 1 (e5 1) * wM 0 = _ at hm
              rw [h0, mul_zero] at hm
              exact hnot_onl5 hm
            have hdet_j1_jz_R :
                (u 0 j_z : ℝ) * (u 1 j1 : ℝ) - (u 1 j_z : ℝ) * (u 0 j1 : ℝ) ≠ 0 := by
              have hdetZ_w : u 0 j1 * w_prim 1 - u 1 j1 * w_prim 0 ≠ 0 := by
                intro h0
                have h5 := congrArg (fun z : ℤ ↦ (z : ZMod 5)) h0
                push_cast at h5
                exact hdet_j1_w5 h5
              have hdetZ : u 0 j_z * u 1 j1 - u 1 j_z * u 0 j1 ≠ 0 := by
                rw [ha0 0, ha0 1, ha0_eq 0, ha0_eq 1]
                have hfac : 5 * (g_prim * w_prim 0) * u 1 j1 - 5 * (g_prim * w_prim 1) * u 0 j1 =
                    (-5 * g_prim) * (u 0 j1 * w_prim 1 - u 1 j1 * w_prim 0) := by ring
                rw [hfac]
                exact mul_ne_zero (mul_ne_zero (by omega) hg_nz) hdetZ_w
              exact_mod_cast hdetZ
            -- Solve `(u · j_z) · θ₀ = 1 / 5` and `(u · j1) · θ₀ = 0` over `ℝ`:
            let D_R : ℝ := (u 0 j_z : ℝ) * (u 1 j1 : ℝ) - (u 1 j_z : ℝ) * (u 0 j1 : ℝ)
            let θ₀ : Fin 2 → ℝ := ![(1 / 5 : ℝ) * (u 1 j1 : ℝ) / D_R,
              -(1 / 5 : ℝ) * (u 0 j1 : ℝ) / D_R]
            have hθ₀_jz : (∑ r : Fin 2, θ₀ r * (u r j_z : ℝ)) = 1 / 5 := by
              dsimp [θ₀]; rw [Fin.sum_univ_two]
              dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
              calc
                (1 / 5 : ℝ) * (u 1 j1 : ℝ) / D_R * (u 0 j_z : ℝ) +
                  -(1 / 5 : ℝ) * (u 0 j1 : ℝ) / D_R * (u 1 j_z : ℝ)
                  = (1 / 5 : ℝ) * D_R / D_R := by dsimp [D_R]; ring
                _ = 1 / 5 := mul_div_cancel_right₀ _ hdet_j1_jz_R
            have hθ₀_j1 : (∑ r : Fin 2, θ₀ r * (u r j1 : ℝ)) = 0 := by
              dsimp [θ₀]; rw [Fin.sum_univ_two]
              dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
              ring
            have hu_comb : ∀ (t : Fin 3) (r : Fin 2),
                (u r (jr t) : ZMod 5) =
                  R3 t 0 * (u r j0 : ZMod 5) + R3 t 1 * (u r j1 : ZMod 5) := by
              intro t r
              dsimp [jr, j0, j1]
              rw [hA_recover _ r, hA_recover _ r, hA_recover _ r]
              have hc0 := hcomb5 t 0; dsimp [M5] at hc0
              have hc1 := hcomb5 t 1; dsimp [M5] at hc1
              rw [hc0, hc1]; ring
            let γ₀ : ℝ := ∑ r : Fin 2, θ₀ r * (u r j0 : ℝ)
            let β : Fin 3 → ℝ := fun t ↦ ∑ r : Fin 2, θ₀ r * (u r (jr t) : ℝ)
            rcases hR3_ss γ₀ β with ⟨m, y0, y1, hm1, hm4, hy1_nz, hd_γ, hd_β⟩
            rcases lift_basis_zmod5_to_int (fun r a ↦ if a = 0 then u r j0 else u r j1)
                (by simpa using hdet_j01) ![y0, y1] with ⟨z, hz_lift⟩
            let θ : Fin 2 → ℝ := fun r ↦ (m : ℝ) * θ₀ r + (z r : ℝ) / 5
            have h10 : (1 : Fin 2) ≠ 0 := by decide
            have hl0 := hz_lift 0; simp only [↓reduceIte, Matrix.cons_val_zero] at hl0
            have hl1 := hz_lift 1; simp only [h10, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero] at hl1
            have hknz5_dist : ∀ q : Fin 5,
                (1 : ℝ) / 5 ≤ distInt (∑ r : Fin 2, θ r * (u r (e₀ (knz5 q)) : ℝ)) := by
              intro q
              obtain ⟨qb, rfl⟩ : ∃ qb : Fin 5, e5 qb = q :=
                ⟨e5.symm q, e5.apply_symm_apply q⟩
              rcases fin5_eq_6 qb with rfl | rfl | rfl | rfl | rfl
              · change (1 : ℝ) / 5 ≤ distInt (∑ r : Fin 2, θ r * (u r j0 : ℝ))
                rw [distInt_zmod5_linear_shift_6 θ₀ m (fun r ↦ u r j0) z y0 hl0]
                exact hd_γ
              · change (1 : ℝ) / 5 ≤ distInt (∑ r : Fin 2, θ r * (u r j1 : ℝ))
                rw [distInt_zmod5_linear_shift_6 θ₀ m (fun r ↦ u r j1) z y1 hl1, hθ₀_j1,
                    mul_zero, zero_add]
                exact fifth_le_distInt_zmod5_div5_6 hy1_nz
              · change (1 : ℝ) / 5 ≤ distInt (∑ r : Fin 2, θ r * (u r (jr 0) : ℝ))
                let S : ZMod 5 := R3 0 0 * y0 + R3 0 1 * y1
                have hmod : (((z 0 * u 0 (jr 0) + z 1 * u 1 (jr 0) : ℤ)) : ZMod 5) = S := by
                  push_cast; rw [hu_comb 0 0, hu_comb 0 1]; push_cast at hl0 hl1
                  calc _ = R3 0 0 * ((z 0 : ZMod 5) * u 0 j0 + (z 1 : ZMod 5) * u 1 j0) +
                           R3 0 1 * ((z 0 : ZMod 5) * u 0 j1 + (z 1 : ZMod 5) * u 1 j1) := by ring
                    _ = S := by rw [hl0, hl1]
                rw [distInt_zmod5_linear_shift_6 θ₀ m (fun r ↦ u r (jr 0)) z S hmod]
                exact hd_β 0
              · change (1 : ℝ) / 5 ≤ distInt (∑ r : Fin 2, θ r * (u r (jr 1) : ℝ))
                let S : ZMod 5 := R3 1 0 * y0 + R3 1 1 * y1
                have hmod : (((z 0 * u 0 (jr 1) + z 1 * u 1 (jr 1) : ℤ)) : ZMod 5) = S := by
                  push_cast; rw [hu_comb 1 0, hu_comb 1 1]; push_cast at hl0 hl1
                  calc _ = R3 1 0 * ((z 0 : ZMod 5) * u 0 j0 + (z 1 : ZMod 5) * u 1 j0) +
                           R3 1 1 * ((z 0 : ZMod 5) * u 0 j1 + (z 1 : ZMod 5) * u 1 j1) := by ring
                    _ = S := by rw [hl0, hl1]
                rw [distInt_zmod5_linear_shift_6 θ₀ m (fun r ↦ u r (jr 1)) z S hmod]
                exact hd_β 1
              · change (1 : ℝ) / 5 ≤ distInt (∑ r : Fin 2, θ r * (u r (jr 2) : ℝ))
                let S : ZMod 5 := R3 2 0 * y0 + R3 2 1 * y1
                have hmod : (((z 0 * u 0 (jr 2) + z 1 * u 1 (jr 2) : ℤ)) : ZMod 5) = S := by
                  push_cast; rw [hu_comb 2 0, hu_comb 2 1]; push_cast at hl0 hl1
                  calc _ = R3 2 0 * ((z 0 : ZMod 5) * u 0 j0 + (z 1 : ZMod 5) * u 1 j0) +
                           R3 2 1 * ((z 0 : ZMod 5) * u 0 j1 + (z 1 : ZMod 5) * u 1 j1) := by ring
                    _ = S := by rw [hl0, hl1]
                rw [distInt_zmod5_linear_shift_6 θ₀ m (fun r ↦ u r (jr 2)) z S hmod]
                exact hd_β 2
            apply hno_pt
            refine ⟨fun j ↦ ∑ r : Fin 2, θ r * (u r j : ℝ), ⟨θ, 0, fun j ↦ by simp⟩, fun j ↦ ?_⟩
            obtain ⟨k, rfl⟩ : ∃ k : Fin 6, e₀ k = j := ⟨e₀.symm j, e₀.apply_symm_apply j⟩
            dsimp only
            by_cases hk_kz : k = k_z
            · subst hk_kz
              change (1 : ℝ) / 5 ≤ distInt (∑ r : Fin 2, θ r * (u r j_z : ℝ))
              have hmod : (((z 0 * u 0 j_z + z 1 * u 1 j_z : ℤ)) : ZMod 5) = 0 := by
                rw [ha0 0, ha0 1]; push_cast
                have h50 : (5 : ZMod 5) = 0 := rfl
                rw [h50]; ring
              rw [distInt_zmod5_linear_shift_6 θ₀ m (fun r ↦ u r j_z) z 0 hmod, hθ₀_jz]
              have h0val : ((0 : ZMod 5).val : ℝ) / 5 = 0 := by dsimp [ZMod.val]; norm_num
              rw [h0val, add_zero]
              exact fifth_le_distInt_mul_fifth_6 hm1 hm4
            · by_cases hk2 : k.1 < 2
              · have hk01 : k = 0 ∨ k = 1 := by
                  interval_cases hm : k.1
                  · exact Or.inl (Fin.ext hm)
                  · exact Or.inr (Fin.ext hm)
                rcases hk01 with rfl | rfl
                · exact hknz5_dist 0
                · exact hknz5_dist 1
              · let t4 : Fin 4 := ⟨k.1 - 2, by omega⟩
                have hne_tz : t4 ≠ t_z := by
                  intro h
                  apply hk_kz
                  ext; have hv := congrArg Fin.val h; dsimp [t4, k_z] at hv ⊢; omega
                rcases Fin.exists_succAbove_eq hne_tz with ⟨d, hd⟩
                rcases fin3_eq_6 d with rfl | rfl | rfl
                · have hkj : knz5 2 = k := Fin.ext (by
                    have hv := congrArg Fin.val hd
                    change (t_z.succAbove 0).1 + 2 = k.1; rw [hv]; dsimp [t4]; omega)
                  rw [← hkj]; exact hknz5_dist 2
                · have hkj : knz5 3 = k := Fin.ext (by
                    have hv := congrArg Fin.val hd
                    change (t_z.succAbove 1).1 + 2 = k.1; rw [hv]; dsimp [t4]; omega)
                  rw [← hkj]; exact hknz5_dist 3
                · have hkj : knz5 4 = k := Fin.ext (by
                    have hv := congrArg Fin.val hd
                    change (t_z.succAbove 2).1 + 2 = k.1; rw [hv]; dsimp [t4]; omega)
                  rw [← hkj]; exact hknz5_dist 4
  -- Step 3: Now `s_cnt = 0`; prove pairwise `2 × 2` non-proportionality via `ℙ^1(𝔽_5)` pigeonhole!
  refine ⟨u, R_u, hU_eq, hR_inv, hcol5_nz, fun j₁ j₂ hne hdet0 ↦ ?_⟩
  have hnz_pair : ∀ j : Fin 6, (u 0 j : ZMod 5) ≠ 0 ∨ (u 1 j : ZMod 5) ≠ 0 := by
    intro j; rcases hcol5_nz j with ⟨r, hr⟩
    rcases fin2_eq_6 r with rfl | rfl; exact Or.inl hr; exact Or.inr hr
  let fLine : Fin 6 → Fin 6 := fun j ↦ p1Idx6 (u 0 j : ZMod 5) (u 1 j : ZMod 5)
  have hnot_inj : ¬ Function.Injective fLine := by
    intro hinj
    have heq : fLine j₁ = fLine j₂ :=
      (p1Idx6_eq_iff _ _ _ _ (hnz_pair j₁) (hnz_pair j₂)).mp hdet0
    exact hne (hinj heq)
  have hnot_surj : ¬ Function.Surjective fLine := fun hsurj ↦
    hnot_inj (Finite.injective_iff_surjective.mpr hsurj)
  unfold Function.Surjective at hnot_surj
  push Not at hnot_surj
  rcases hnot_surj with ⟨l_miss, hl_miss⟩
  let dv := p1DualVec6 l_miss
  let z : Fin 2 → ℤ := ![(dv.1.val : ℤ), (dv.2.val : ℤ)]
  let θ : Fin 2 → ℝ := fun r ↦ ((1 : ℕ) : ℝ) * (0 : Fin 2 → ℝ) r + (z r : ℝ) / 5
  apply hno_pt
  refine ⟨fun j ↦ ∑ r : Fin 2, θ r * (u r j : ℝ), ⟨θ, 0, fun j ↦ by simp⟩, fun j ↦ ?_⟩
  let S : ZMod 5 := (u 0 j : ZMod 5) * dv.1 + (u 1 j : ZMod 5) * dv.2
  have hS_nz : S ≠ 0 := p1DualVec6_dot_nz _ _ l_miss (hnz_pair j) (hl_miss j)
  have hmod : (((z 0 * u 0 j + z 1 * u 1 j : ℤ)) : ZMod 5) = S := by
    dsimp [z, S]; push_cast; simp; ring
  rw [distInt_zmod5_linear_shift_6 (0 : Fin 2 → ℝ) 1 (fun r ↦ u r j) z S hmod]
  have h0sum : ((1 : ℕ) : ℝ) * (∑ r : Fin 2, (0 : Fin 2 → ℝ) r * (u r j : ℝ)) = 0 := by simp
  rw [h0sum, zero_add]
  exact fifth_le_distInt_zmod5_div5_6 hS_nz

end TruthMines.LonelyRunnerCodimensionFour
