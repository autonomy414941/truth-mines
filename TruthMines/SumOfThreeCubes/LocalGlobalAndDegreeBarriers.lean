import TruthMines.SumOfThreeCubes.Defs
import Mathlib.NumberTheory.FLT.Three
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Universal All-Moduli Local-Solvability Barrier and Degree-Two Polynomial Parametrization Barrier

Establishes two complementary method barriers for the Sum of Three Cubes Problem:

1. **Universal Hensel-CRT Local-Solvability Barrier (`locally_solvable_all_moduli_iff_admissibleModNine`,
   `no_modular_obstruction_for_openBelowThousand`)**:
   An integer `k` is a sum of three cubes modulo **every** positive integer `M ≥ 1` if and only if
   `k % 9 ∉ {4, 5}`. In particular, for all seven remaining open integers below `1000`
   (`{114, 390, 627, 633, 732, 921, 975}`), `x ^ 3 + y ^ 3 + z ^ 3 ≡ n [ZMOD M]` is solvable for
   every modulus `M ≥ 1`, ruling out any single-modulus congruence or local `p`-adic Hasse
   obstruction.
2. **Sharp Degree-Two Polynomial Parametrization Barrier (`quadratic_polynomial_family_rigidity`,
   `no_quadratic_polynomial_family_for_noncube`)**:
   Using Fermat's Last Theorem for exponent `3` (`fermatLastTheoremThree`), proves that any triple
   of rational polynomials of degree at most `2` whose cubes sum to a constant `k : ℚ` either
   consists of three constants or has two opposite polynomials (`X + Y = 0`) and a constant third
   polynomial (`k = c ^ 3`). Hence Lehmer's degree-three parameterization of `k = 2` is strictly
   degree-optimal over `ℚ[t]`, and no non-cube `k` (including `2`, `3`, and all seven open integers
   below `1000`) admits a nonconstant polynomial family of degree at most `2`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.SumOfThreeCubes

/-! ## Section 1: Pure `ZMod p` coset-sum solvability for primes `p ≥ 5` -/

private theorem card_Closed_dvd {p : ℕ} [Fact p.Prime] {C : Finset (ZMod p)}
    (hC_pos : 0 < C.card)
    (hC_ne : ∀ c ∈ C, c ≠ 0)
    (hC_mul : ∀ a ∈ C, ∀ b ∈ C, a * b ∈ C)
    (hC_inv : ∀ c ∈ C, c⁻¹ ∈ C) :
    ∀ B : Finset (ZMod p), (∀ x ∈ B, x ≠ 0) → (∀ c ∈ C, ∀ x ∈ B, c * x ∈ B) →
      C.card ∣ B.card := by
  intro B
  induction hcard : B.card using Nat.strong_induction_on generalizing B with
  | h n ih =>
    intro hB_ne hB_closed
    by_cases hB_empty : B = ∅
    · subst hB_empty
      simp at hcard
      subst hcard
      exact dvd_zero _
    · rcases Finset.nonempty_iff_ne_empty.mpr hB_empty with ⟨b, hb⟩
      have hb0 : b ≠ 0 := hB_ne b hb
      let O : Finset (ZMod p) := C.image (fun c => c * b)
      have hinj : Function.Injective (fun c : ZMod p => c * b) := mul_left_injective₀ hb0
      have hO_card : O.card = C.card := Finset.card_image_of_injective C hinj
      have hO_sub : O ⊆ B := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨c, hc, rfl⟩
        exact hB_closed c hc b hb
      let B' : Finset (ZMod p) := B \ O
      have hB'_card : B'.card = B.card - C.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hO_sub, hO_card]
      have hB'_lt : B'.card < n := by
        rw [hB'_card, hcard]
        have hle : C.card ≤ B.card := hO_card ▸ Finset.card_le_card hO_sub
        omega
      have hB'_ne : ∀ x ∈ B', x ≠ 0 := fun x hx => hB_ne x (Finset.sdiff_subset hx)
      have hB'_closed : ∀ c ∈ C, ∀ x ∈ B', c * x ∈ B' := by
        intro c hc x hx
        rcases Finset.mem_sdiff.mp hx with ⟨hxB, hxO⟩
        refine Finset.mem_sdiff.mpr ⟨hB_closed c hc x hxB, ?_⟩
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨c', hc', heq⟩
        apply hxO
        refine Finset.mem_image.mpr ⟨c⁻¹ * c', hC_mul _ (hC_inv c hc) _ hc', ?_⟩
        have hc0 : c ≠ 0 := hC_ne c hc
        calc
          c⁻¹ * c' * b = c⁻¹ * (c' * b) := by ring
          _ = c⁻¹ * (c * x) := by rw [← heq]
          _ = (c⁻¹ * c) * x := by ring
          _ = x := by rw [inv_mul_cancel₀ hc0, one_mul]
      have hdvd' : C.card ∣ B'.card := ih B'.card hB'_lt B' rfl hB'_ne hB'_closed
      have hsum_card : n = B'.card + C.card := by
        have hle : C.card ≤ B.card := hO_card ▸ Finset.card_le_card hO_sub
        omega
      rw [hsum_card]
      exact dvd_add hdvd' (dvd_refl _)

private theorem exists_three_cubes_zmod_prime_ge_five {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    (k : ZMod p) :
    ∃ x y z : ZMod p, x ≠ 0 ∧ x ^ 3 + y ^ 3 + z ^ 3 = k := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hmod : p % 3 = 1
  · have hp7 : 7 ≤ p := by
      by_contra hlt
      have : p = 5 := by omega
      omega
    let m : ℕ := (p - 1) / 3
    have hm_eq : 3 * m = p - 1 := by omega
    have hm_ge : 2 ≤ m := by omega
    have hm_lt : m < p := by omega
    let U : Finset (ZMod p) := Finset.univ.erase 0
    have hU_card : U.card = p - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
    let C : Finset (ZMod p) := U.image (fun u => u ^ 3)
    have h1_mem : (1 : ZMod p) ∈ C := by
      refine Finset.mem_image.mpr ⟨1, ?_, one_pow 3⟩
      exact Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ 1⟩
    have hm1_mem : (-1 : ZMod p) ∈ C := by
      refine Finset.mem_image.mpr ⟨-1, ?_, by ring⟩
      exact Finset.mem_erase.mpr ⟨neg_ne_zero.mpr one_ne_zero, Finset.mem_univ (-1)⟩
    have hC_ne : ∀ c ∈ C, c ≠ 0 := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨u, hu, rfl⟩
      exact pow_ne_zero 3 (Finset.mem_erase.mp hu).1
    have hC_pow : ∀ c ∈ C, c ^ m = 1 := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨u, hu, rfl⟩
      rw [← pow_mul, hm_eq]
      exact ZMod.pow_card_sub_one_eq_one (Finset.mem_erase.mp hu).1
    have hC_mul : ∀ a ∈ C, ∀ b ∈ C, a * b ∈ C := by
      intro a ha b hb
      rcases Finset.mem_image.mp ha with ⟨ua, hua, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨ub, hub, rfl⟩
      refine Finset.mem_image.mpr ⟨ua * ub, ?_, by ring⟩
      exact Finset.mem_erase.mpr
        ⟨mul_ne_zero (Finset.mem_erase.mp hua).1 (Finset.mem_erase.mp hub).1, Finset.mem_univ _⟩
    have hC_inv : ∀ c ∈ C, c⁻¹ ∈ C := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨u, hu, rfl⟩
      have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
      refine Finset.mem_image.mpr ⟨u⁻¹, ?_, (inv_pow u 3)⟩
      exact Finset.mem_erase.mpr ⟨inv_ne_zero hu0, Finset.mem_univ _⟩
    have hC_le : C.card ≤ m := by
      let P : Polynomial (ZMod p) := Polynomial.X ^ m - 1
      have hP_deg : P.natDegree = m := Polynomial.natDegree_X_pow_sub_C
      have hP_ne : P ≠ 0 := by
        intro h0
        have : P.natDegree = 0 := by rw [h0, Polynomial.natDegree_zero]
        omega
      have hsub : C ⊆ P.roots.toFinset := by
        intro c hc
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
        simp [P, hC_pow c hc]
      calc
        C.card ≤ P.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
        _ = m := hP_deg
    have hC_ge : m ≤ C.card := by
      have hmul_le : U.card ≤ 3 * C.card := by
        have hfib : ∀ c ∈ C, (U.filter (fun u => u ^ 3 = c)).card ≤ 3 := by
          intro c _
          let Q : Polynomial (ZMod p) := Polynomial.X ^ 3 - Polynomial.C c
          have hQ_deg : Q.natDegree = 3 := Polynomial.natDegree_X_pow_sub_C
          have hQ_ne : Q ≠ 0 := by
            intro h0
            have : Q.natDegree = 0 := by rw [h0, Polynomial.natDegree_zero]
            omega
          have hsub : U.filter (fun u => u ^ 3 = c) ⊆ Q.roots.toFinset := by
            intro u hu
            have hu_eq : u ^ 3 = c := (Finset.mem_filter.mp hu).2
            rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def]
            simp [Q, hu_eq]
          calc
            (U.filter (fun u => u ^ 3 = c)).card ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
            _ ≤ Q.roots.card := Multiset.toFinset_card_le _
            _ ≤ Q.natDegree := Polynomial.card_roots' Q
            _ = 3 := hQ_deg
        have hsum := Finset.card_le_mul_card_image U 3 hfib
        simpa [C, mul_comm] using hsum
      omega
    have hC_card : C.card = m := le_antisymm hC_le hC_ge
    by_cases hk0 : k = 0
    · subst hk0
      exact ⟨1, -1, 0, one_ne_zero, by ring⟩
    · let C0 : Finset (ZMod p) := insert 0 C
      let S : Finset (ZMod p) := (C0.product C0).image (fun ab => ab.1 + ab.2)
      have h0_C0 : (0 : ZMod p) ∈ C0 := Finset.mem_insert_self 0 C
      have h0_S : (0 : ZMod p) ∈ S := by
        refine Finset.mem_image.mpr ⟨(0, 0), Finset.mem_product.mpr ⟨h0_C0, h0_C0⟩, add_zero 0⟩
      have hC_sub_S : C ⊆ S.erase 0 := by
        intro c hc
        refine Finset.mem_erase.mpr ⟨hC_ne c hc, ?_⟩
        refine Finset.mem_image.mpr ⟨(c, 0),
          Finset.mem_product.mpr ⟨Finset.mem_insert_of_mem hc, h0_C0⟩, add_zero c⟩
      have hC0_mul : ∀ c ∈ C, ∀ x ∈ C0, c * x ∈ C0 := by
        intro c hc x hx
        rcases Finset.mem_insert.mp hx with rfl | hxC
        · rw [mul_zero]; exact h0_C0
        · exact Finset.mem_insert_of_mem (hC_mul c hc x hxC)
      have hS_mul : ∀ c ∈ C, ∀ s ∈ S, c * s ∈ S := by
        intro c hc s hs
        rcases Finset.mem_image.mp hs with ⟨⟨a, b⟩, hab, rfl⟩
        rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
        refine Finset.mem_image.mpr ⟨(c * a, c * b),
          Finset.mem_product.mpr ⟨hC0_mul c hc a ha, hC0_mul c hc b hb⟩, ( mul_add c a b ).symm⟩
      have hSe_closed : ∀ c ∈ C, ∀ s ∈ S.erase 0, c * s ∈ S.erase 0 := by
        intro c hc s hs
        rcases Finset.mem_erase.mp hs with ⟨hs0, hsS⟩
        exact Finset.mem_erase.mpr ⟨mul_ne_zero (hC_ne c hc) hs0, hS_mul c hc s hsS⟩
      have hdvd_Se : m ∣ (S.erase 0).card := by
        rw [← hC_card]
        exact card_Closed_dvd (by omega) hC_ne hC_mul hC_inv (S.erase 0)
          (fun x hx => (Finset.mem_erase.mp hx).1) hSe_closed
      have hSe_gt : m < (S.erase 0).card := by
        have hge : m ≤ (S.erase 0).card := hC_card ▸ Finset.card_le_card hC_sub_S
        by_contra hnot_gt
        have heq_card : (S.erase 0).card = C.card := by omega
        have hSe_eq : S.erase 0 = C := (Finset.eq_of_subset_of_card_le hC_sub_S (by omega)).symm
        have hS_eq_C0 : S = C0 := by
          ext x
          by_cases hx0 : x = 0
          · subst hx0; simp [h0_S, h0_C0]
          · constructor
            · intro hxS
              have : x ∈ C := hSe_eq ▸ Finset.mem_erase.mpr ⟨hx0, hxS⟩
              exact Finset.mem_insert_of_mem this
            · intro hxC0
              rcases Finset.mem_insert.mp hxC0 with rfl | hxC
              · exact absurd rfl hx0
              · have : x ∈ S.erase 0 := hSe_eq.symm ▸ hxC
                exact (Finset.mem_erase.mp this).2
        have hnat_mem : ∀ n : ℕ, (n : ZMod p) ∈ C0 := by
          intro n
          induction n with
          | zero => simpa using h0_C0
          | succ n ih =>
            have h1_C0 : (1 : ZMod p) ∈ C0 := Finset.mem_insert_of_mem h1_mem
            have hsum_S : ((n : ZMod p) + 1) ∈ S :=
              Finset.mem_image.mpr ⟨((n : ZMod p), 1), Finset.mem_product.mpr ⟨ih, h1_C0⟩, rfl⟩
            rw [hS_eq_C0] at hsum_S
            simpa using hsum_S
        have hall : C0 = Finset.univ := by
          ext x
          refine ⟨fun _ => Finset.mem_univ x, fun _ => ?_⟩
          rw [← ZMod.natCast_zmod_val x]
          exact hnat_mem x.val
        have hC0_card : C0.card = m + 1 := by
          rw [Finset.card_insert_of_notMem (fun h0 => hC_ne 0 h0 rfl), hC_card]
        have hp_card : C0.card = p := by rw [hall, Finset.card_univ, ZMod.card]
        omega
      let K : Finset (ZMod p) := C.image (fun c => k - c)
      by_cases hinter : (K ∩ S).Nonempty
      · rcases hinter with ⟨w, hw⟩
        rcases Finset.mem_inter.mp hw with ⟨hwK, hwS⟩
        rcases Finset.mem_image.mp hwK with ⟨c, hc, hwc⟩
        rcases Finset.mem_image.mp hwS with ⟨⟨a, b⟩, hab, hwab⟩
        rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
        rcases Finset.mem_image.mp hc with ⟨x, hx, rfl⟩
        have ha_cube : ∃ y : ZMod p, y ^ 3 = a := by
          rcases Finset.mem_insert.mp ha with rfl | haC
          · exact ⟨0, by ring⟩
          · rcases Finset.mem_image.mp haC with ⟨y, _, rfl⟩; exact ⟨y, rfl⟩
        have hb_cube : ∃ z : ZMod p, z ^ 3 = b := by
          rcases Finset.mem_insert.mp hb with rfl | hbC
          · exact ⟨0, by ring⟩
          · rcases Finset.mem_image.mp hbC with ⟨z, _, rfl⟩; exact ⟨z, rfl⟩
        rcases ha_cube with ⟨y, rfl⟩
        rcases hb_cube with ⟨z, rfl⟩
        refine ⟨x, y, z, (Finset.mem_erase.mp hx).1, ?_⟩
        linear_combination hwab - hwc
      · exfalso
        have hdisj : Disjoint K S := Finset.not_nonempty_iff_eq_empty.mp hinter |>
          Finset.disjoint_iff_inter_eq_empty.mpr
        have hSe_le : (S.erase 0).card ≤ 3 * m := by
          have hsub : S.erase 0 ⊆ U := by
            intro x hx
            exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
          have := Finset.card_le_card hsub
          omega
        rcases hdvd_Se with ⟨t, ht⟩
        have ht_gt : 1 < t := by nlinarith
        have ht_le : t ≤ 3 := by nlinarith
        have ht_cases : t = 2 ∨ t = 3 := by omega
        have hS_card : S.card = (S.erase 0).card + 1 :=
          (Finset.card_erase_add_one h0_S).symm
        rcases ht_cases with rfl | rfl
        · have hK_card : K.card = m := by
            rw [← hC_card]
            exact Finset.card_image_of_injective C (fun a b h => by linear_combination -h)
          have hunion_card : (K ∪ S).card = p := by
            rw [Finset.card_union_of_disjoint hdisj, hK_card, hS_card, ht]
            omega
          have hunion_eq : K ∪ S = Finset.univ :=
            Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [Finset.card_univ, ZMod.card, hunion_card])
          have hK_compl : K = Finset.univ \ S := by
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
            constructor
            · intro hxK hxS
              exact Finset.disjoint_left.mp hdisj hxK hxS
            · intro hx_notS
              have hx_un : x ∈ K ∪ S := hunion_eq.symm ▸ Finset.mem_univ x
              exact (Finset.mem_union.mp hx_un).resolve_right hx_notS
          have hCe_pos : 0 < (C.erase 1).card := by
            rw [Finset.card_erase_of_mem h1_mem, hC_card]
            omega
          rcases Finset.card_pos.mp hCe_pos with ⟨c, hc_er⟩
          rcases Finset.mem_erase.mp hc_er with ⟨hc1, hcC⟩
          have hc0 : c ≠ 0 := hC_ne c hcC
          have hc_sub_ne : c - 1 ≠ 0 := sub_ne_zero.mpr hc1
          have hC_img : C.image (fun u => c * u) = C := by
            apply Finset.eq_of_subset_of_card_le
            · intro y hy
              rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
              exact hC_mul c hcC u hu
            · rw [Finset.card_image_of_injective C (mul_right_injective₀ hc0)]
          have hsum_C : (∑ u ∈ C, u) = 0 := by
            have h1 : (∑ x ∈ C.image (fun u => c * u), x) = ∑ u ∈ C, u := by rw [hC_img]
            rw [Finset.sum_image (fun a _ b _ h => mul_right_injective₀ hc0 h),
              ← Finset.mul_sum] at h1
            have h2 : (c - 1) * (∑ u ∈ C, u) = 0 := by linear_combination h1
            exact (mul_eq_zero.mp h2).resolve_left hc_sub_ne
          have hK_closed : ∀ x ∈ K, c * x ∈ K := by
            intro x hxK
            rw [hK_compl] at hxK ⊢
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hxK ⊢
            intro hcxS
            apply hxK
            have hcinv : c⁻¹ ∈ C := hC_inv c hcC
            have : c⁻¹ * (c * x) ∈ S := hS_mul c⁻¹ hcinv (c * x) hcxS
            rwa [← mul_assoc, inv_mul_cancel₀ hc0, one_mul] at this
          have hK_img : K.image (fun x => c * x) = K := by
            apply Finset.eq_of_subset_of_card_le
            · intro y hy
              rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
              exact hK_closed x hx
            · rw [Finset.card_image_of_injective K (mul_right_injective₀ hc0)]
          have hsum_K : (∑ x ∈ K, x) = 0 := by
            have h1 : (∑ y ∈ K.image (fun x => c * x), y) = ∑ x ∈ K, x := by rw [hK_img]
            rw [Finset.sum_image (fun a _ b _ h => mul_right_injective₀ hc0 h),
              ← Finset.mul_sum] at h1
            have h2 : (c - 1) * (∑ x ∈ K, x) = 0 := by linear_combination h1
            exact (mul_eq_zero.mp h2).resolve_left hc_sub_ne
          have hsum_K_eval : (∑ x ∈ K, x) = (m : ZMod p) * k := by
            dsimp [K]
            rw [Finset.sum_image (fun a _ b _ h => by linear_combination -h)]
            rw [Finset.sum_sub_distrib, Finset.sum_const, hC_card, hsum_C, sub_zero, nsmul_eq_mul]
          rw [hsum_K_eval] at hsum_K
          have hm_ne_zero : (m : ZMod p) ≠ 0 := by
            intro hm0
            have hdvd : p ∣ m := (ZMod.natCast_eq_zero_iff m p).mp hm0
            have := Nat.le_of_dvd (by omega) hdvd
            omega
          exact mul_ne_zero hm_ne_zero hk0 hsum_K
        · have hS_univ : S = Finset.univ :=
            Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [Finset.card_univ, ZMod.card]; omega)
          have hK_pos : 0 < K.card := by
            rw [Finset.card_image_of_injective C (fun a b h => by linear_combination -h), hC_card]
            omega
          rcases Finset.card_pos.mp hK_pos with ⟨y, hyK⟩
          exact Finset.disjoint_left.mp hdisj hyK (hS_univ.symm ▸ Finset.mem_univ y)
  · have hmod2 : p % 3 = 2 := by
      have hp3 : p ≠ 3 := by omega
      have hndvd : ¬ (3 ∣ p) := fun h => hp3 ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h).symm
      omega
    by_cases hk0 : k = 0
    · subst hk0
      exact ⟨1, -1, 0, one_ne_zero, by ring⟩
    · let d : ℕ := (2 * p - 1) / 3
      have hd : 3 * d = 2 * (p - 1) + 1 := by omega
      refine ⟨k ^ d, 0, 0, pow_ne_zero d hk0, ?_⟩
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      rw [← pow_mul, mul_comm d 3, hd, pow_add, pow_one, mul_comm 2 (p - 1), pow_mul,
        ZMod.pow_card_sub_one_eq_one hk0, one_pow, one_mul]

/-! ## Section 2: Hensel lifting for `p ≥ 5`, `p = 2`, and `p = 3`, plus CRT assembly -/

private theorem lift_cube_prime_ge_five {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    {t x₀ : ℤ} (hx₀ : ¬ ((p : ℤ) ∣ x₀)) (h0 : x₀ ^ 3 ≡ t [ZMOD (p : ℤ)]) (e : ℕ) :
    ∃ x : ℤ, x ^ 3 ≡ t [ZMOD (p : ℤ) ^ e] := by
  have : Fact p.Prime := ⟨hp⟩
  suffices h : ∀ m : ℕ, 1 ≤ m → ∃ x : ℤ, x ≡ x₀ [ZMOD (p : ℤ)] ∧ x ^ 3 ≡ t [ZMOD (p : ℤ) ^ m] by
    by_cases he : 1 ≤ e
    · rcases h e he with ⟨x, _, hxe⟩; exact ⟨x, hxe⟩
    · have he0 : e = 0 := by omega
      subst he0
      exact ⟨0, Int.modEq_one⟩
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      exact ⟨x₀, Int.ModEq.refl x₀, by simpa using h0⟩
    · rcases ih (by omega) with ⟨x, hxx₀, hxm⟩
      rcases hxm.symm.dvd with ⟨q, hq⟩
      have hx_ne : (x : ZMod p) ≠ 0 := by
        intro hx0
        have hpx : (p : ℤ) ∣ x := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hx0
        have hpx₀ : (p : ℤ) ∣ x₀ := by
          rcases hxx₀.dvd with ⟨u, hu⟩
          rcases hpx with ⟨v, rfl⟩
          exact ⟨v + u, by linear_combination hu⟩
        exact hx₀ hpx₀
      have h3_ne : (3 : ZMod p) ≠ 0 := by
        intro h30
        have hp3 : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h30
        have := Nat.le_of_dvd (by norm_num) hp3
        omega
      have hderiv_ne : (3 * (x : ZMod p) ^ 2) ≠ 0 :=
        mul_ne_zero h3_ne (pow_ne_zero 2 hx_ne)
      let u_z : ZMod p := -(q : ZMod p) * (3 * (x : ZMod p) ^ 2)⁻¹
      let u : ℤ := (u_z.val : ℤ)
      let x' : ℤ := x + u * (p : ℤ) ^ m
      refine ⟨x', ?_, ?_⟩
      · have hpm : (p : ℤ) ∣ (p : ℤ) ^ m := dvd_pow_self (p : ℤ) hm0
        have hstep : x' ≡ x [ZMOD (p : ℤ)] :=
          Int.modEq_iff_dvd.mpr (by dsimp [x']; rcases hpm with ⟨r, hr⟩; exact ⟨-u * r, by linear_combination -u * hr⟩)
        exact hstep.trans hxx₀
      · have hu_cast : (u : ZMod p) = u_z := by
          dsimp [u]
          exact_mod_cast ZMod.natCast_zmod_val u_z
        have hzero_z : ((q + 3 * x ^ 2 * u : ℤ) : ZMod p) = 0 := by
          push_cast
          rw [hu_cast]
          dsimp [u_z]
          calc
            (q : ZMod p) + 3 * (x : ZMod p) ^ 2 * (-(q : ZMod p) * (3 * (x : ZMod p) ^ 2)⁻¹)
              = (q : ZMod p) - (q : ZMod p) * ((3 * (x : ZMod p) ^ 2) * (3 * (x : ZMod p) ^ 2)⁻¹) := by ring
            _ = (q : ZMod p) - (q : ZMod p) * 1 := by rw [mul_inv_cancel₀ hderiv_ne]
            _ = 0 := by ring
        rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hzero_z with ⟨s, hs⟩
        symm
        rw [Int.modEq_iff_dvd]
        refine ⟨s + 3 * x * u ^ 2 * (p : ℤ) ^ (m - 1) + u ^ 3 * (p : ℤ) ^ (2 * m - 1), ?_⟩
        have h2m : (p : ℤ) ^ (2 * m) = (p : ℤ) ^ (m + 1) * (p : ℤ) ^ (m - 1) := by
          rw [← pow_add]; congr 1; omega
        have h3m : (p : ℤ) ^ (3 * m) = (p : ℤ) ^ (m + 1) * (p : ℤ) ^ (2 * m - 1) := by
          rw [← pow_add]; congr 1; omega
        have hpow : (p : ℤ) ^ (m + 1) = (p : ℤ) * (p : ℤ) ^ m := by rw [pow_succ']
        dsimp [x']
        calc
          (x + u * (p : ℤ) ^ m) ^ 3 - t
            = (x ^ 3 - t) + 3 * x ^ 2 * u * (p : ℤ) ^ m +
                3 * x * u ^ 2 * (p : ℤ) ^ (2 * m) + u ^ 3 * (p : ℤ) ^ (3 * m) := by ring
          _ = (p : ℤ) ^ m * q + 3 * x ^ 2 * u * (p : ℤ) ^ m +
                3 * x * u ^ 2 * ((p : ℤ) ^ (m + 1) * (p : ℤ) ^ (m - 1)) +
                u ^ 3 * ((p : ℤ) ^ (m + 1) * (p : ℤ) ^ (2 * m - 1)) := by rw [hq, h2m, h3m]
          _ = (q + 3 * x ^ 2 * u) * (p : ℤ) ^ m +
                (p : ℤ) ^ (m + 1) * (3 * x * u ^ 2 * (p : ℤ) ^ (m - 1) +
                  u ^ 3 * (p : ℤ) ^ (2 * m - 1)) := by ring
          _ = ((p : ℤ) * s) * (p : ℤ) ^ m +
                (p : ℤ) ^ (m + 1) * (3 * x * u ^ 2 * (p : ℤ) ^ (m - 1) +
                  u ^ 3 * (p : ℤ) ^ (2 * m - 1)) := by rw [hs]
          _ = (p : ℤ) ^ (m + 1) * (s + 3 * x * u ^ 2 * (p : ℤ) ^ (m - 1) +
                u ^ 3 * (p : ℤ) ^ (2 * m - 1)) := by rw [hpow]; ring

private theorem lift_cube_two_pow {t : ℤ} (ht : t % 2 = 1) (e : ℕ) :
    ∃ x : ℤ, x % 2 = 1 ∧ x ^ 3 ≡ t [ZMOD (2 : ℤ) ^ e] := by
  suffices h : ∀ m : ℕ, 1 ≤ m → ∃ x : ℤ, x % 2 = 1 ∧ x ^ 3 ≡ t [ZMOD (2 : ℤ) ^ m] by
    by_cases he : 1 ≤ e
    · exact h e he
    · have he0 : e = 0 := by omega
      subst he0
      exact ⟨1, by norm_num, Int.modEq_one⟩
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      refine ⟨1, by norm_num, ?_⟩
      rw [Int.modEq_iff_dvd]
      exact ⟨(t - 1) / 2, by omega⟩
    · rcases ih (by omega) with ⟨x, hx_odd, hxm⟩
      rcases hxm.symm.dvd with ⟨q, hq⟩
      let u : ℤ := q % 2
      let x' : ℤ := x + u * (2 : ℤ) ^ m
      refine ⟨x', ?_, ?_⟩
      · have h2m : (2 : ℤ) ∣ (2 : ℤ) ^ m := dvd_pow_self (2 : ℤ) hm0
        rcases h2m with ⟨r, hr⟩
        dsimp [x']
        rw [hr, show x + u * (2 * r) = x + 2 * (u * r) by ring]
        omega
      · have hx2_odd : (3 * x ^ 2) % 2 = 1 := by
          have hdiv : x = 2 * (x / 2) + 1 := by omega
          have hring : 3 * x ^ 2 = 2 * (6 * (x / 2) ^ 2 + 6 * (x / 2) + 1) + 1 := by
            conv_lhs => rw [hdiv]
            ring
          omega
        have hsum_even : (q + 3 * x ^ 2 * u) % 2 = 0 := by
          dsimp [u]
          have : (3 * x ^ 2 * (q % 2)) % 2 = (q % 2) % 2 := by
            rcases (show q % 2 = 0 ∨ q % 2 = 1 by omega) with hq0 | hq1
            · rw [hq0]; norm_num
            · rw [hq1, mul_one]; omega
          omega
        have hs_exists : ∃ s : ℤ, q + 3 * x ^ 2 * u = 2 * s :=
          ⟨(q + 3 * x ^ 2 * u) / 2, by omega⟩
        rcases hs_exists with ⟨s, hs⟩
        symm
        rw [Int.modEq_iff_dvd]
        refine ⟨s + 3 * x * u ^ 2 * (2 : ℤ) ^ (m - 1) + u ^ 3 * (2 : ℤ) ^ (2 * m - 1), ?_⟩
        have h2m : (2 : ℤ) ^ (2 * m) = (2 : ℤ) ^ (m + 1) * (2 : ℤ) ^ (m - 1) := by
          rw [← pow_add]; congr 1; omega
        have h3m : (2 : ℤ) ^ (3 * m) = (2 : ℤ) ^ (m + 1) * (2 : ℤ) ^ (2 * m - 1) := by
          rw [← pow_add]; congr 1; omega
        have hpow : (2 : ℤ) ^ (m + 1) = 2 * (2 : ℤ) ^ m := by rw [pow_succ']
        dsimp [x']
        calc
          (x + u * (2 : ℤ) ^ m) ^ 3 - t
            = (x ^ 3 - t) + 3 * x ^ 2 * u * (2 : ℤ) ^ m +
                3 * x * u ^ 2 * (2 : ℤ) ^ (2 * m) + u ^ 3 * (2 : ℤ) ^ (3 * m) := by ring
          _ = (2 : ℤ) ^ m * q + 3 * x ^ 2 * u * (2 : ℤ) ^ m +
                3 * x * u ^ 2 * ((2 : ℤ) ^ (m + 1) * (2 : ℤ) ^ (m - 1)) +
                u ^ 3 * ((2 : ℤ) ^ (m + 1) * (2 : ℤ) ^ (2 * m - 1)) := by rw [hq, h2m, h3m]
          _ = (q + 3 * x ^ 2 * u) * (2 : ℤ) ^ m +
                (2 : ℤ) ^ (m + 1) * (3 * x * u ^ 2 * (2 : ℤ) ^ (m - 1) +
                  u ^ 3 * (2 : ℤ) ^ (2 * m - 1)) := by ring
          _ = (2 * s) * (2 : ℤ) ^ m +
                (2 : ℤ) ^ (m + 1) * (3 * x * u ^ 2 * (2 : ℤ) ^ (m - 1) +
                  u ^ 3 * (2 : ℤ) ^ (2 * m - 1)) := by rw [hs]
          _ = (2 : ℤ) ^ (m + 1) * (s + 3 * x * u ^ 2 * (2 : ℤ) ^ (m - 1) +
                u ^ 3 * (2 : ℤ) ^ (2 * m - 1)) := by rw [hpow]; ring

private theorem lift_cube_three_pow {t x₀ : ℤ} (hx₀ : x₀ % 3 ≠ 0)
    (h0 : x₀ ^ 3 ≡ t [ZMOD 9]) (e : ℕ) :
    ∃ x : ℤ, x ^ 3 ≡ t [ZMOD (3 : ℤ) ^ e] := by
  suffices h : ∀ m : ℕ, 2 ≤ m → ∃ x : ℤ, x % 3 ≠ 0 ∧ x ^ 3 ≡ t [ZMOD (3 : ℤ) ^ m] by
    by_cases he : 2 ≤ e
    · rcases h e he with ⟨x, _, hxe⟩; exact ⟨x, hxe⟩
    · rcases h 2 (by omega) with ⟨x, _, hx2⟩
      have hdvd : (3 : ℤ) ^ e ∣ (3 : ℤ) ^ 2 := pow_dvd_pow (3 : ℤ) (by omega)
      exact ⟨x, hx2.of_dvd hdvd⟩
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm2 : m < 2
    · have hm1 : m = 1 := by omega
      subst hm1
      exact ⟨x₀, hx₀, by simpa using h0⟩
    · rcases ih (by omega) with ⟨x, hx_mod, hxm⟩
      rcases hxm.symm.dvd with ⟨q, hq⟩
      let u : ℤ := (-q) % 3
      let x' : ℤ := x + u * (3 : ℤ) ^ (m - 1)
      refine ⟨x', ?_, ?_⟩
      · have h3d : (3 : ℤ) ∣ (3 : ℤ) ^ (m - 1) := dvd_pow_self (3 : ℤ) (by omega)
        rcases h3d with ⟨r, hr⟩
        dsimp [x']
        rw [hr, show x + u * (3 * r) = x + 3 * (u * r) by ring]
        omega
      · have hx2_one : (x ^ 2) % 3 = 1 := by
          set qx : ℤ := x / 3
          set rx : ℤ := x % 3
          have hdiv : x = 3 * qx + rx := by omega
          rcases (show rx = 1 ∨ rx = 2 by omega) with h1 | h2
          · have hring : x ^ 2 = 3 * (3 * qx ^ 2 + 2 * qx) + 1 := by
              rw [hdiv, h1]; ring
            omega
          · have hring : x ^ 2 = 3 * (3 * qx ^ 2 + 4 * qx + 1) + 1 := by
              rw [hdiv, h2]; ring
            omega
        have hsum_three : (q + x ^ 2 * u) % 3 = 0 := by
          dsimp [u]
          set qx2 : ℤ := (x ^ 2) / 3
          have hdiv : x ^ 2 = 3 * qx2 + 1 := by omega
          have hring : q + x ^ 2 * ((-q) % 3) =
              3 * (qx2 * ((-q) % 3)) + (q + ((-q) % 3)) := by
            rw [hdiv]; ring
          omega
        rcases (⟨(q + x ^ 2 * u) / 3, by omega⟩ : ∃ s : ℤ, q + x ^ 2 * u = 3 * s) with ⟨s, hs⟩
        symm
        rw [Int.modEq_iff_dvd]
        refine ⟨s + x * u ^ 2 * (3 : ℤ) ^ (m - 2) + u ^ 3 * (3 : ℤ) ^ (2 * m - 4), ?_⟩
        have hp1 : 3 * (3 : ℤ) ^ (m - 1) = (3 : ℤ) ^ m := by
          have : m = (m - 1) + 1 := by omega
          conv_rhs => rw [this, pow_succ']
        have hp2 : 3 * (3 : ℤ) ^ (2 * (m - 1)) = (3 : ℤ) ^ (m + 1) * (3 : ℤ) ^ (m - 2) := by
          have : (3 : ℤ) ^ (2 * (m - 1) + 1) = 3 * (3 : ℤ) ^ (2 * (m - 1)) := by rw [pow_succ']
          rw [← this, ← pow_add]; congr 1; omega
        have hp3 : (3 : ℤ) ^ (3 * (m - 1)) = (3 : ℤ) ^ (m + 1) * (3 : ℤ) ^ (2 * m - 4) := by
          rw [← pow_add]; congr 1; omega
        have hpow : (3 : ℤ) ^ (m + 1) = 3 * (3 : ℤ) ^ m := by rw [pow_succ']
        dsimp [x']
        calc
          (x + u * (3 : ℤ) ^ (m - 1)) ^ 3 - t
            = (x ^ 3 - t) + x ^ 2 * u * (3 * (3 : ℤ) ^ (m - 1)) +
                x * u ^ 2 * (3 * (3 : ℤ) ^ (2 * (m - 1))) +
                u ^ 3 * (3 : ℤ) ^ (3 * (m - 1)) := by ring
          _ = (3 : ℤ) ^ m * q + x ^ 2 * u * (3 : ℤ) ^ m +
                x * u ^ 2 * ((3 : ℤ) ^ (m + 1) * (3 : ℤ) ^ (m - 2)) +
                u ^ 3 * ((3 : ℤ) ^ (m + 1) * (3 : ℤ) ^ (2 * m - 4)) := by rw [hq, hp1, hp2, hp3]
          _ = (q + x ^ 2 * u) * (3 : ℤ) ^ m +
                (3 : ℤ) ^ (m + 1) * (x * u ^ 2 * (3 : ℤ) ^ (m - 2) +
                  u ^ 3 * (3 : ℤ) ^ (2 * m - 4)) := by ring
          _ = (3 * s) * (3 : ℤ) ^ m +
                (3 : ℤ) ^ (m + 1) * (x * u ^ 2 * (3 : ℤ) ^ (m - 2) +
                  u ^ 3 * (3 : ℤ) ^ (2 * m - 4)) := by rw [hs]
          _ = (3 : ℤ) ^ (m + 1) * (s + x * u ^ 2 * (3 : ℤ) ^ (m - 2) +
                u ^ 3 * (3 : ℤ) ^ (2 * m - 4)) := by rw [hpow]; ring

private theorem exists_three_cubes_prime_pow {p : ℕ} (hp : Nat.Prime p) {k : ℤ}
    (hadm : IsLocallyAdmissibleModNine k) (e : ℕ) :
    ∃ x y z : ℤ, (x ^ 3 + y ^ 3 + z ^ 3) ≡ k [ZMOD (p : ℤ) ^ e] := by
  by_cases hp2 : p = 2
  · subst hp2
    rcases (show k % 2 = 0 ∨ k % 2 = 1 by omega) with hk0 | hk1
    · rcases lift_cube_two_pow (t := k - 1) (by omega) e with ⟨x, _, hx⟩
      refine ⟨x, 1, 0, ?_⟩
      simpa using hx.add_right 1
    · rcases lift_cube_two_pow (t := k) hk1 e with ⟨x, _, hx⟩
      exact ⟨x, 0, 0, by simpa using hx⟩
  · by_cases hp3 : p = 3
    · subst hp3
      dsimp [IsLocallyAdmissibleModNine] at hadm
      have hcases : k % 9 = 0 ∨ k % 9 = 1 ∨ k % 9 = 2 ∨ k % 9 = 3 ∨
          k % 9 = 6 ∨ k % 9 = 7 ∨ k % 9 = 8 := by omega
      have hbase : ∃ x₀ y z : ℤ, x₀ % 3 ≠ 0 ∧ x₀ ^ 3 ≡ (k - y ^ 3 - z ^ 3) [ZMOD 9] := by
        rcases hcases with h | h | h | h | h | h | h
        · exact ⟨1, -1, 0, by omega, show (1 : ℤ) ^ 3 % 9 = (k - (-1) ^ 3 - 0 ^ 3) % 9 by omega⟩
        · exact ⟨1, 0, 0, by omega, show (1 : ℤ) ^ 3 % 9 = (k - 0 ^ 3 - 0 ^ 3) % 9 by omega⟩
        · exact ⟨1, 1, 0, by omega, show (1 : ℤ) ^ 3 % 9 = (k - 1 ^ 3 - 0 ^ 3) % 9 by omega⟩
        · exact ⟨1, 1, 1, by omega, show (1 : ℤ) ^ 3 % 9 = (k - 1 ^ 3 - 1 ^ 3) % 9 by omega⟩
        · exact ⟨2, 2, 2, by omega, show (2 : ℤ) ^ 3 % 9 = (k - 2 ^ 3 - 2 ^ 3) % 9 by omega⟩
        · exact ⟨2, 2, 0, by omega, show (2 : ℤ) ^ 3 % 9 = (k - 2 ^ 3 - 0 ^ 3) % 9 by omega⟩
        · exact ⟨2, 0, 0, by omega, show (2 : ℤ) ^ 3 % 9 = (k - 0 ^ 3 - 0 ^ 3) % 9 by omega⟩
      rcases hbase with ⟨x₀, y, z, hx₀, hmod9⟩
      rcases lift_cube_three_pow hx₀ hmod9 e with ⟨x, hxe⟩
      refine ⟨x, y, z, ?_⟩
      have htmp := (hxe.add_right (y ^ 3)).add_right (z ^ 3)
      rwa [show k - y ^ 3 - z ^ 3 + y ^ 3 + z ^ 3 = k by ring] at htmp
    · have hp5 : 5 ≤ p := by
        have := hp.two_le
        by_contra hlt
        have : p = 4 := by omega
        subst this
        exact absurd hp (by decide)
      rcases exists_three_cubes_zmod_prime_ge_five hp hp5 (k : ZMod p) with ⟨xz, yz, zz, hxz, hsum⟩
      let x₀ : ℤ := xz.val
      let y : ℤ := yz.val
      let z : ℤ := zz.val
      have hx₀_ndvd : ¬ ((p : ℤ) ∣ x₀) := by
        intro hdvd
        apply hxz
        have hcast : (x₀ : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd x₀ p).mpr hdvd
        have : (x₀ : ZMod p) = xz := by
          dsimp [x₀]
          have : Fact p.Prime := ⟨hp⟩
          exact_mod_cast ZMod.natCast_zmod_val xz
        rw [← this, hcast]
      have hmodp : x₀ ^ 3 ≡ (k - y ^ 3 - z ^ 3) [ZMOD (p : ℤ)] := by
        have : Fact p.Prime := ⟨hp⟩
        have hcast : (((x₀ ^ 3 - (k - y ^ 3 - z ^ 3)) : ℤ) : ZMod p) = 0 := by
          push_cast
          dsimp [x₀, y, z]
          have hx_c : ((xz.val : ℕ) : ZMod p) = xz := ZMod.natCast_zmod_val xz
          have hy_c : ((yz.val : ℕ) : ZMod p) = yz := ZMod.natCast_zmod_val yz
          have hz_c : ((zz.val : ℕ) : ZMod p) = zz := ZMod.natCast_zmod_val zz
          have hx_i : ((xz.val : ℤ) : ZMod p) = xz := by exact_mod_cast hx_c
          have hy_i : ((yz.val : ℤ) : ZMod p) = yz := by exact_mod_cast hy_c
          have hz_i : ((zz.val : ℤ) : ZMod p) = zz := by exact_mod_cast hz_c
          rw [hx_i, hy_i, hz_i]
          linear_combination hsum
        rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hcast with ⟨r, hr⟩
        exact Int.modEq_iff_dvd.mpr ⟨-r, by linarith⟩
      rcases lift_cube_prime_ge_five hp hp5 hx₀_ndvd hmodp e with ⟨x, hxe⟩
      refine ⟨x, y, z, ?_⟩
      have htmp := (hxe.add_right (y ^ 3)).add_right (z ^ 3)
      rwa [show k - y ^ 3 - z ^ 3 + y ^ 3 + z ^ 3 = k by ring] at htmp

private theorem int_crt {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n)
    (a b : ℤ) :
    ∃ x : ℤ, x ≡ a [ZMOD (m : ℤ)] ∧ x ≡ b [ZMOD (n : ℤ)] := by
  let a_nat : ℕ := (a % (m : ℤ)).toNat
  let b_nat : ℕ := (b % (n : ℤ)).toNat
  have ha_eq : (a_nat : ℤ) = a % (m : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg a (by omega))
  have hb_eq : (b_nat : ℤ) = b % (n : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg b (by omega))
  let c := Nat.chineseRemainder hcop a_nat b_nat
  refine ⟨(c.val : ℤ), ?_, ?_⟩
  · have h1 : (c.val : ℤ) ≡ (a_nat : ℤ) [ZMOD (m : ℤ)] :=
      Int.natCast_modEq_iff.mpr c.property.1
    rw [ha_eq] at h1
    exact h1.trans (Int.mod_modEq a (m : ℤ))
  · have h2 : (c.val : ℤ) ≡ (b_nat : ℤ) [ZMOD (n : ℤ)] :=
      Int.natCast_modEq_iff.mpr c.property.2
    rw [hb_eq] at h2
    exact h2.trans (Int.mod_modEq b (n : ℤ))

private theorem strip_prime_power (p : ℕ) (hp : 1 < p) :
    ∀ M : ℕ, 0 < M → ∃ e R : ℕ, ¬ (p ∣ R) ∧ 0 < R ∧ M = p ^ e * R := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro hM
    by_cases hdvd : p ∣ M
    · rcases hdvd with ⟨M', rfl⟩
      have hM'_pos : 0 < M' := by
        by_contra h0
        have : M' = 0 := by omega
        subst this
        omega
      have hM'_lt : M' < p * M' := by nlinarith
      rcases ih M' hM'_lt hM'_pos with ⟨e, R, hndvd, hR_pos, hEq⟩
      exact ⟨e + 1, R, hndvd, hR_pos, by rw [hEq, pow_succ', mul_assoc]⟩
    · exact ⟨0, M, hdvd, hM, by simp⟩

/-- **Universal All-Moduli Local-Solvability Barrier**:
For every integer `k`, the congruence `x ^ 3 + y ^ 3 + z ^ 3 ≡ k [ZMOD M]` is solvable for
**every** modulus `M ≥ 1` if and only if `k % 9 ∉ {4, 5}`. -/
theorem locally_solvable_all_moduli_iff_admissibleModNine (k : ℤ) :
    (∀ M : ℕ, 1 ≤ M → ∃ x y z : ℤ, (x ^ 3 + y ^ 3 + z ^ 3) ≡ k [ZMOD (M : ℤ)]) ↔
      IsLocallyAdmissibleModNine k := by
  constructor
  · intro hall
    rcases hall 9 (by omega) with ⟨x, y, z, h9⟩
    have hmod : (x ^ 3 + y ^ 3 + z ^ 3) % 9 = k % 9 := h9
    have hadm := isLocallyAdmissibleModNine_of_isSumOfThreeCubes ⟨x, y, z, rfl⟩
    dsimp [IsLocallyAdmissibleModNine] at hadm ⊢
    omega
  · intro hadm M
    induction M using Nat.strong_induction_on with
    | h M ih =>
      intro hM
      by_cases hM1 : M = 1
      · subst hM1
        exact ⟨0, 0, 0, Int.modEq_one⟩
      · have hM_gt : 1 < M := by omega
        let p : ℕ := M.minFac
        have hp : Nat.Prime p := Nat.minFac_prime (by omega)
        have hp_dvd : p ∣ M := Nat.minFac_dvd M
        rcases strip_prime_power p hp.one_lt M (by omega) with ⟨e, R, hndvd, hR_pos, hEq⟩
        have he_pos : 1 ≤ e := by
          by_contra he0
          have : e = 0 := by omega
          subst this
          simp at hEq
          subst hEq
          exact hndvd hp_dvd
        have hpe_gt : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
        have hR_lt : R < M := by
          rw [hEq]
          nlinarith
        rcases exists_three_cubes_prime_pow hp hadm e with ⟨x₁, y₁, z₁, hsol₁⟩
        rcases ih R hR_lt (by omega) with ⟨x₂, y₂, z₂, hsol₂⟩
        have hcop : Nat.Coprime (p ^ e) R :=
          (hp.coprime_iff_not_dvd.mpr hndvd).pow_left e
        have hpe_pos : 0 < p ^ e := by positivity
        rcases int_crt hpe_pos hR_pos hcop x₁ x₂ with ⟨x, hx₁, hx₂⟩
        rcases int_crt hpe_pos hR_pos hcop y₁ y₂ with ⟨y, hy₁, hy₂⟩
        rcases int_crt hpe_pos hR_pos hcop z₁ z₂ with ⟨z, hz₁, hz₂⟩
        refine ⟨x, y, z, ?_⟩
        have hmod₁ : (x ^ 3 + y ^ 3 + z ^ 3) ≡ k [ZMOD ((p ^ e : ℕ) : ℤ)] := by
          have := ((hx₁.pow 3).add (hy₁.pow 3)).add (hz₁.pow 3)
          push_cast
          exact this.trans hsol₁
        have hmod₂ : (x ^ 3 + y ^ 3 + z ^ 3) ≡ k [ZMOD (R : ℤ)] := by
          have := ((hx₂.pow 3).add (hy₂.pow 3)).add (hz₂.pow 3)
          exact this.trans hsol₂
        rw [hEq, Nat.cast_mul]
        rw [Int.modEq_iff_dvd] at hmod₁ hmod₂ ⊢
        have hnat_dvd₁ : p ^ e ∣ (k - (x ^ 3 + y ^ 3 + z ^ 3)).natAbs :=
          Int.ofNat_dvd_left.mp hmod₁
        have hnat_dvd₂ : R ∣ (k - (x ^ 3 + y ^ 3 + z ^ 3)).natAbs :=
          Int.ofNat_dvd_left.mp hmod₂
        have hnat_prod : p ^ e * R ∣ (k - (x ^ 3 + y ^ 3 + z ^ 3)).natAbs :=
          hcop.mul_dvd_of_dvd_of_dvd hnat_dvd₁ hnat_dvd₂
        exact Int.ofNat_dvd_left.mpr (by simpa using hnat_prod)

/-- **Local-Global Barrier for All Seven Open Integers Below `1000`**:
Every `n ∈ OpenBelowThousandSet` (`{114, 390, 627, 633, 732, 921, 975}`) is a sum of three
cubes modulo **every** positive integer `M ≥ 1`. -/
theorem no_modular_obstruction_for_openBelowThousand {n : ℕ}
    (hn : n ∈ OpenBelowThousandSet) (M : ℕ) (hM : 1 ≤ M) :
    ∃ x y z : ℤ, (x ^ 3 + y ^ 3 + z ^ 3) ≡ (n : ℤ) [ZMOD (M : ℤ)] := by
  have hadm : IsLocallyAdmissibleModNine (n : ℤ) :=
    (all_openBelowThousand_mod_nine_three_or_six.2 n hn).2
  exact (locally_solvable_all_moduli_iff_admissibleModNine (n : ℤ)).mpr hadm M hM

/-! ## Section 3: Sharp Degree-Two Polynomial Parametrization Barrier via FLT-3 -/

private theorem rat_flt_three {a b c : ℚ} (h : a ^ 3 + b ^ 3 + c ^ 3 = 0) :
    a = 0 ∨ b = 0 ∨ c = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  by_cases hb : b = 0
  · exact Or.inr (Or.inl hb)
  by_cases hc : c = 0
  · exact Or.inr (Or.inr hc)
  exfalso
  let D : ℕ := a.den * b.den * c.den
  have hD_pos : 0 < D := Nat.mul_pos (Nat.mul_pos a.pos b.pos) c.pos
  let A : ℤ := a.num * (b.den : ℤ) * (c.den : ℤ)
  let B : ℤ := b.num * (a.den : ℤ) * (c.den : ℤ)
  let C : ℤ := c.num * (a.den : ℤ) * (b.den : ℤ)
  have hA_eq : (A : ℚ) = a * (D : ℚ) := by
    dsimp [A, D]
    push_cast
    have ha_den : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.pos.ne'
    calc
      (a.num : ℚ) * (b.den : ℚ) * (c.den : ℚ)
        = ((a.num : ℚ) / (a.den : ℚ)) * ((a.den : ℚ) * (b.den : ℚ) * (c.den : ℚ)) := by
            field_simp [ha_den]
      _ = a * ((a.den : ℚ) * (b.den : ℚ) * (c.den : ℚ)) := by rw [Rat.num_div_den]
  have hB_eq : (B : ℚ) = b * (D : ℚ) := by
    dsimp [B, D]
    push_cast
    have hb_den : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.pos.ne'
    calc
      (b.num : ℚ) * (a.den : ℚ) * (c.den : ℚ)
        = ((b.num : ℚ) / (b.den : ℚ)) * ((a.den : ℚ) * (b.den : ℚ) * (c.den : ℚ)) := by
            field_simp [hb_den]
      _ = b * ((a.den : ℚ) * (b.den : ℚ) * (c.den : ℚ)) := by rw [Rat.num_div_den]
  have hC_eq : (C : ℚ) = c * (D : ℚ) := by
    dsimp [C, D]
    push_cast
    have hc_den : (c.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr c.pos.ne'
    calc
      (c.num : ℚ) * (a.den : ℚ) * (b.den : ℚ)
        = ((c.num : ℚ) / (c.den : ℚ)) * ((a.den : ℚ) * (b.den : ℚ) * (c.den : ℚ)) := by
            field_simp [hc_den]
      _ = c * ((a.den : ℚ) * (b.den : ℚ) * (c.den : ℚ)) := by rw [Rat.num_div_den]
  have hABC_q : (A : ℚ) ^ 3 + (B : ℚ) ^ 3 + (C : ℚ) ^ 3 = 0 := by
    rw [hA_eq, hB_eq, hC_eq]
    calc
      (a * (D : ℚ)) ^ 3 + (b * (D : ℚ)) ^ 3 + (c * (D : ℚ)) ^ 3
        = (a ^ 3 + b ^ 3 + c ^ 3) * (D : ℚ) ^ 3 := by ring
      _ = 0 := by rw [h, zero_mul]
  have hABC : A ^ 3 + B ^ 3 + C ^ 3 = 0 := by exact_mod_cast hABC_q
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  have hA0 : A ≠ 0 := fun h0 => mul_ne_zero ha hD_ne (by rw [← hA_eq, h0, Int.cast_zero])
  have hB0 : B ≠ 0 := fun h0 => mul_ne_zero hb hD_ne (by rw [← hB_eq, h0, Int.cast_zero])
  have hC0 : C ≠ 0 := fun h0 => mul_ne_zero hc hD_ne (by rw [← hC_eq, h0, Int.cast_zero])
  have int_flt : ∀ {u v w : ℤ}, u ≠ 0 → v ≠ 0 → w ≠ 0 → u ^ 3 + v ^ 3 + w ^ 3 ≠ 0 := by
    intro u v w hu hv hw hsum
    have pos_neg : ∀ {x y z : ℤ}, 0 < x → 0 < y → z < 0 → x ^ 3 + y ^ 3 + z ^ 3 ≠ 0 := by
      intro x y z hx hy hz hxyz
      have hxn : (x.natAbs : ℤ) = x := Int.natAbs_of_nonneg (le_of_lt hx)
      have hyn : (y.natAbs : ℤ) = y := Int.natAbs_of_nonneg (le_of_lt hy)
      have hzn : (z.natAbs : ℤ) = -z := by omega
      have hnat_z : (x.natAbs : ℤ) ^ 3 + (y.natAbs : ℤ) ^ 3 = (z.natAbs : ℤ) ^ 3 := by
        rw [hxn, hyn, hzn]
        linear_combination hxyz
      have hnat : x.natAbs ^ 3 + y.natAbs ^ 3 = z.natAbs ^ 3 := by exact_mod_cast hnat_z
      exact fermatLastTheoremThree x.natAbs y.natAbs z.natAbs
        (Int.natAbs_ne_zero.mpr (ne_of_gt hx))
        (Int.natAbs_ne_zero.mpr (ne_of_gt hy))
        (Int.natAbs_ne_zero.mpr (ne_of_lt hz)) hnat
    rcases lt_or_gt_of_ne hu with hu_neg | hu_pos <;>
      rcases lt_or_gt_of_ne hv with hv_neg | hv_pos <;>
      rcases lt_or_gt_of_ne hw with hw_neg | hw_pos
    · have : u ^ 3 + v ^ 3 + w ^ 3 < 0 := by
        have : u ^ 3 < 0 := Odd.pow_neg (by decide) hu_neg
        have : v ^ 3 < 0 := Odd.pow_neg (by decide) hv_neg
        have : w ^ 3 < 0 := Odd.pow_neg (by decide) hw_neg
        linarith
      linarith
    · exact pos_neg (neg_pos.mpr hu_neg) (neg_pos.mpr hv_neg) (neg_neg_of_pos hw_pos)
        (by linear_combination -hsum)
    · exact pos_neg (neg_pos.mpr hu_neg) (neg_pos.mpr hw_neg) (neg_neg_of_pos hv_pos)
        (by linear_combination -hsum)
    · exact pos_neg hv_pos hw_pos hu_neg (by linear_combination hsum)
    · exact pos_neg (neg_pos.mpr hv_neg) (neg_pos.mpr hw_neg) (neg_neg_of_pos hu_pos)
        (by linear_combination -hsum)
    · exact pos_neg hu_pos hw_pos hv_neg (by linear_combination hsum)
    · exact pos_neg hu_pos hv_pos hw_neg hsum
    · have : 0 < u ^ 3 + v ^ 3 + w ^ 3 := by positivity
      linarith
  exact int_flt hA0 hB0 hC0 hABC

private theorem degree_six_zero_coeffs {c₀ c₁ c₂ c₃ c₄ c₅ c₆ : ℚ}
    (h : ∀ t : ℚ, c₆ * t ^ 6 + c₅ * t ^ 5 + c₄ * t ^ 4 + c₃ * t ^ 3 +
      c₂ * t ^ 2 + c₁ * t + c₀ = 0) :
    c₆ = 0 ∧ c₅ = 0 ∧ c₄ = 0 ∧ c₃ = 0 ∧ c₂ = 0 ∧ c₁ = 0 ∧ c₀ = 0 := by
  have h0 := h 0
  have h1 := h 1
  have hm1 := h (-1)
  have h2 := h 2
  have hm2 := h (-2)
  have h3 := h 3
  have hm3 := h (-3)
  norm_num at h0 h1 hm1 h2 hm2 h3 hm3
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private theorem quadratic_pair_collapse {a₁ b₁ c₁ a₂ b₂ c₂ b₃ c₃ k : ℚ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ = -a₁)
    (h : ∀ t : ℚ, (a₁ * t ^ 2 + b₁ * t + c₁) ^ 3 + (a₂ * t ^ 2 + b₂ * t + c₂) ^ 3 +
      (b₃ * t + c₃) ^ 3 = k) :
    a₂ = -a₁ ∧ b₂ = -b₁ ∧ c₂ = -c₁ ∧ b₃ = 0 ∧ c₃ ^ 3 = k := by
  subst ha₂
  have hpoly : ∀ t : ℚ,
      (0 : ℚ) * t ^ 6 +
      (3 * a₁ ^ 2 * (b₁ + b₂)) * t ^ 5 +
      (3 * a₁ * (b₁ ^ 2 - b₂ ^ 2) + 3 * a₁ ^ 2 * (c₁ + c₂)) * t ^ 4 +
      (b₁ ^ 3 + b₂ ^ 3 + b₃ ^ 3 + 6 * a₁ * (b₁ * c₁ - b₂ * c₂)) * t ^ 3 +
      (3 * (b₁ ^ 2 * c₁ + b₂ ^ 2 * c₂ + b₃ ^ 2 * c₃) + 3 * a₁ * (c₁ ^ 2 - c₂ ^ 2)) * t ^ 2 +
      (3 * (b₁ * c₁ ^ 2 + b₂ * c₂ ^ 2 + b₃ * c₃ ^ 2)) * t +
      (c₁ ^ 3 + c₂ ^ 3 + c₃ ^ 3 - k) = 0 := by
    intro t
    have ht := h t
    linear_combination ht
  have hc := degree_six_zero_coeffs hpoly
  have ha1_sq : a₁ ^ 2 ≠ 0 := pow_ne_zero 2 ha₁
  have hb : b₂ = -b₁ := by
    have h5 := hc.2.1
    have : b₁ + b₂ = 0 := by
      have hmul : (3 * a₁ ^ 2) * (b₁ + b₂) = 0 := by linear_combination h5
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) ha1_sq)
    linarith
  subst hb
  have hc12 : c₂ = -c₁ := by
    have h4 := hc.2.2.1
    have hmul : (3 * a₁ ^ 2) * (c₁ + c₂) = 0 := by linear_combination h4
    have : c₁ + c₂ = 0 :=
      (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) ha1_sq)
    linarith
  subst hc12
  have hb3 : b₃ = 0 := by
    have h3 := hc.2.2.2.1
    have hb3_cube : b₃ ^ 3 = 0 := by linear_combination h3
    exact eq_zero_of_pow_eq_zero hb3_cube
  subst hb3
  have hk_eq : c₃ ^ 3 = k := by
    have h0 := hc.2.2.2.2.2.2
    linear_combination h0
  exact ⟨rfl, rfl, rfl, rfl, hk_eq⟩

private theorem linear_triple_collapse {b₁ c₁ b₂ c₂ b₃ c₃ k : ℚ}
    (h : ∀ t : ℚ, (b₁ * t + c₁) ^ 3 + (b₂ * t + c₂) ^ 3 + (b₃ * t + c₃) ^ 3 = k) :
    (b₁ = 0 ∧ b₂ = 0 ∧ b₃ = 0) ∨ (∃ c : ℚ, c ^ 3 = k) := by
  by_cases hall : b₁ = 0 ∧ b₂ = 0 ∧ b₃ = 0
  · exact Or.inl hall
  · right
    have hpoly : ∀ t : ℚ,
        (0 : ℚ) * t ^ 6 + (0 : ℚ) * t ^ 5 + (0 : ℚ) * t ^ 4 +
        (b₁ ^ 3 + b₂ ^ 3 + b₃ ^ 3) * t ^ 3 +
        (3 * (b₁ ^ 2 * c₁ + b₂ ^ 2 * c₂ + b₃ ^ 2 * c₃)) * t ^ 2 +
        (3 * (b₁ * c₁ ^ 2 + b₂ * c₂ ^ 2 + b₃ * c₃ ^ 2)) * t +
        (c₁ ^ 3 + c₂ ^ 3 + c₃ ^ 3 - k) = 0 := by
      intro t
      linear_combination h t
    have hc := degree_six_zero_coeffs hpoly
    rcases rat_flt_three hc.2.2.2.1 with hb₁ | hb₂ | hb₃
    · subst hb₁
      have hb₂_ne : b₂ ≠ 0 := by
        intro hb₂0
        subst hb₂0
        have : b₃ ^ 3 = 0 := by linear_combination hc.2.2.2.1
        exact hall ⟨rfl, rfl, eq_zero_of_pow_eq_zero this⟩
      have hb₃_eq : b₃ = -b₂ := by
        have hfac : (b₂ + b₃) * ((b₂ - b₃ / 2) ^ 2 + (3 / 4 : ℚ) * b₃ ^ 2) = 0 := by
          linear_combination hc.2.2.2.1
        rcases mul_eq_zero.mp hfac with hsum | hqf
        · linarith
        · have hb30 : b₃ = 0 := by nlinarith [sq_nonneg (b₂ - b₃ / 2), sq_nonneg b₃]
          subst hb30
          have : b₂ ^ 3 = 0 := by linear_combination hc.2.2.2.1
          exact absurd (eq_zero_of_pow_eq_zero this) hb₂_ne
      subst hb₃_eq
      have hc₂₃ : c₃ = -c₂ := by
        have hmul : (3 * b₂ ^ 2) * (c₂ + c₃) = 0 := by linear_combination hc.2.2.2.2.1
        have : c₂ + c₃ = 0 :=
          (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hb₂_ne))
        linarith
      subst hc₂₃
      exact ⟨c₁, by linear_combination hc.2.2.2.2.2.2⟩
    · subst hb₂
      have hb₁_ne : b₁ ≠ 0 := by
        intro hb₁0
        subst hb₁0
        have : b₃ ^ 3 = 0 := by linear_combination hc.2.2.2.1
        exact hall ⟨rfl, rfl, eq_zero_of_pow_eq_zero this⟩
      have hb₃_eq : b₃ = -b₁ := by
        have hfac : (b₁ + b₃) * ((b₁ - b₃ / 2) ^ 2 + (3 / 4 : ℚ) * b₃ ^ 2) = 0 := by
          linear_combination hc.2.2.2.1
        rcases mul_eq_zero.mp hfac with hsum | hqf
        · linarith
        · have hb30 : b₃ = 0 := by nlinarith [sq_nonneg (b₁ - b₃ / 2), sq_nonneg b₃]
          subst hb30
          have : b₁ ^ 3 = 0 := by linear_combination hc.2.2.2.1
          exact absurd (eq_zero_of_pow_eq_zero this) hb₁_ne
      subst hb₃_eq
      have hc₁₃ : c₃ = -c₁ := by
        have hmul : (3 * b₁ ^ 2) * (c₁ + c₃) = 0 := by linear_combination hc.2.2.2.2.1
        have : c₁ + c₃ = 0 :=
          (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hb₁_ne))
        linarith
      subst hc₁₃
      exact ⟨c₂, by linear_combination hc.2.2.2.2.2.2⟩
    · subst hb₃
      have hb₁_ne : b₁ ≠ 0 := by
        intro hb₁0
        subst hb₁0
        have : b₂ ^ 3 = 0 := by linear_combination hc.2.2.2.1
        exact hall ⟨rfl, eq_zero_of_pow_eq_zero this, rfl⟩
      have hb₂_eq : b₂ = -b₁ := by
        have hfac : (b₁ + b₂) * ((b₁ - b₂ / 2) ^ 2 + (3 / 4 : ℚ) * b₂ ^ 2) = 0 := by
          linear_combination hc.2.2.2.1
        rcases mul_eq_zero.mp hfac with hsum | hqf
        · linarith
        · have hb20 : b₂ = 0 := by nlinarith [sq_nonneg (b₁ - b₂ / 2), sq_nonneg b₂]
          subst hb20
          have : b₁ ^ 3 = 0 := by linear_combination hc.2.2.2.1
          exact absurd (eq_zero_of_pow_eq_zero this) hb₁_ne
      subst hb₂_eq
      have hc₁₂ : c₂ = -c₁ := by
        have hmul : (3 * b₁ ^ 2) * (c₁ + c₂) = 0 := by linear_combination hc.2.2.2.2.1
        have : c₁ + c₂ = 0 :=
          (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hb₁_ne))
        linarith
      subst hc₁₂
      exact ⟨c₃, by linear_combination hc.2.2.2.2.2.2⟩

/-- **Sharp Degree-Two Polynomial Parametrization Rigidity over `ℚ`**:
If three rational polynomials of degree at most `2` satisfy
`(a₁ t² + b₁ t + c₁)³ + (a₂ t² + b₂ t + c₂)³ + (a₃ t² + b₃ t + c₃)³ = k` for all `t : ℚ`,
then either all three polynomials are constant (`a₁ = a₂ = a₃ = b₁ = b₂ = b₃ = 0`), or `k`
is already a rational cube (`∃ c : ℚ, c ^ 3 = k`). -/
theorem quadratic_polynomial_family_rigidity {a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ k : ℚ}
    (h : ∀ t : ℚ, (a₁ * t ^ 2 + b₁ * t + c₁) ^ 3 + (a₂ * t ^ 2 + b₂ * t + c₂) ^ 3 +
      (a₃ * t ^ 2 + b₃ * t + c₃) ^ 3 = k) :
    (a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 ∧ b₁ = 0 ∧ b₂ = 0 ∧ b₃ = 0) ∨ (∃ c : ℚ, c ^ 3 = k) := by
  by_cases ha_all : a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0
  · rcases ha_all with ⟨rfl, rfl, rfl⟩
    have hlin : ∀ t : ℚ, (b₁ * t + c₁) ^ 3 + (b₂ * t + c₂) ^ 3 + (b₃ * t + c₃) ^ 3 = k := by
      intro t; simpa using h t
    rcases linear_triple_collapse hlin with ⟨rfl, rfl, rfl⟩ | hcube
    · exact Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact Or.inr hcube
  · right
    have hlead : a₁ ^ 3 + a₂ ^ 3 + a₃ ^ 3 = 0 := by
      have hpoly : ∀ t : ℚ,
          (a₁ ^ 3 + a₂ ^ 3 + a₃ ^ 3) * t ^ 6 +
          (3 * (a₁ ^ 2 * b₁ + a₂ ^ 2 * b₂ + a₃ ^ 2 * b₃)) * t ^ 5 +
          (3 * (a₁ * b₁ ^ 2 + a₂ * b₂ ^ 2 + a₃ * b₃ ^ 2 + a₁ ^ 2 * c₁ + a₂ ^ 2 * c₂ + a₃ ^ 2 * c₃)) * t ^ 4 +
          (b₁ ^ 3 + b₂ ^ 3 + b₃ ^ 3 + 6 * (a₁ * b₁ * c₁ + a₂ * b₂ * c₂ + a₃ * b₃ * c₃)) * t ^ 3 +
          (3 * (b₁ ^ 2 * c₁ + b₂ ^ 2 * c₂ + b₃ ^ 2 * c₃ + a₁ * c₁ ^ 2 + a₂ * c₂ ^ 2 + a₃ * c₃ ^ 2)) * t ^ 2 +
          (3 * (b₁ * c₁ ^ 2 + b₂ * c₂ ^ 2 + b₃ * c₃ ^ 2)) * t +
          (c₁ ^ 3 + c₂ ^ 3 + c₃ ^ 3 - k) = 0 := by
        intro t
        linear_combination h t
      exact (degree_six_zero_coeffs hpoly).1
    rcases rat_flt_three hlead with ha₁ | ha₂ | ha₃
    · subst ha₁
      have ha₂_ne : a₂ ≠ 0 := by
        intro ha₂0
        subst ha₂0
        have : a₃ ^ 3 = 0 := by linear_combination hlead
        exact ha_all ⟨rfl, rfl, eq_zero_of_pow_eq_zero this⟩
      have ha₃_eq : a₃ = -a₂ := by
        have hfac : (a₂ + a₃) * ((a₂ - a₃ / 2) ^ 2 + (3 / 4 : ℚ) * a₃ ^ 2) = 0 := by
          linear_combination hlead
        rcases mul_eq_zero.mp hfac with hsum | hqf
        · linarith
        · have ha30 : a₃ = 0 := by nlinarith [sq_nonneg (a₂ - a₃ / 2), sq_nonneg a₃]
          subst ha30
          have : a₂ ^ 3 = 0 := by linear_combination hlead
          exact absurd (eq_zero_of_pow_eq_zero this) ha₂_ne
      have hswap : ∀ t : ℚ, (a₂ * t ^ 2 + b₂ * t + c₂) ^ 3 + (a₃ * t ^ 2 + b₃ * t + c₃) ^ 3 +
          (b₁ * t + c₁) ^ 3 = k := fun t => by linear_combination h t
      rcases quadratic_pair_collapse ha₂_ne ha₃_eq hswap with ⟨_, _, _, _, hk_eq⟩
      exact ⟨c₁, hk_eq⟩
    · subst ha₂
      have ha₁_ne : a₁ ≠ 0 := by
        intro ha₁0
        subst ha₁0
        have : a₃ ^ 3 = 0 := by linear_combination hlead
        exact ha_all ⟨rfl, rfl, eq_zero_of_pow_eq_zero this⟩
      have ha₃_eq : a₃ = -a₁ := by
        have hfac : (a₁ + a₃) * ((a₁ - a₃ / 2) ^ 2 + (3 / 4 : ℚ) * a₃ ^ 2) = 0 := by
          linear_combination hlead
        rcases mul_eq_zero.mp hfac with hsum | hqf
        · linarith
        · have ha30 : a₃ = 0 := by nlinarith [sq_nonneg (a₁ - a₃ / 2), sq_nonneg a₃]
          subst ha30
          have : a₁ ^ 3 = 0 := by linear_combination hlead
          exact absurd (eq_zero_of_pow_eq_zero this) ha₁_ne
      have hswap : ∀ t : ℚ, (a₁ * t ^ 2 + b₁ * t + c₁) ^ 3 + (a₃ * t ^ 2 + b₃ * t + c₃) ^ 3 +
          (b₂ * t + c₂) ^ 3 = k := fun t => by linear_combination h t
      rcases quadratic_pair_collapse ha₁_ne ha₃_eq hswap with ⟨_, _, _, _, hk_eq⟩
      exact ⟨c₂, hk_eq⟩
    · subst ha₃
      have ha₁_ne : a₁ ≠ 0 := by
        intro ha₁0
        subst ha₁0
        have : a₂ ^ 3 = 0 := by linear_combination hlead
        exact ha_all ⟨rfl, eq_zero_of_pow_eq_zero this, rfl⟩
      have ha₂_eq : a₂ = -a₁ := by
        have hfac : (a₁ + a₂) * ((a₁ - a₂ / 2) ^ 2 + (3 / 4 : ℚ) * a₂ ^ 2) = 0 := by
          linear_combination hlead
        rcases mul_eq_zero.mp hfac with hsum | hqf
        · linarith
        · have ha20 : a₂ = 0 := by nlinarith [sq_nonneg (a₁ - a₂ / 2), sq_nonneg a₂]
          subst ha20
          have : a₁ ^ 3 = 0 := by linear_combination hlead
          exact absurd (eq_zero_of_pow_eq_zero this) ha₁_ne
      have hswap : ∀ t : ℚ, (a₁ * t ^ 2 + b₁ * t + c₁) ^ 3 + (a₂ * t ^ 2 + b₂ * t + c₂) ^ 3 +
          (b₃ * t + c₃) ^ 3 = k := fun t => by linear_combination h t
      rcases quadratic_pair_collapse ha₁_ne ha₂_eq hswap with ⟨_, _, _, _, hk_eq⟩
      exact ⟨c₃, hk_eq⟩

private theorem rat_cube_iff_int_cube (k : ℤ) :
    (∃ c : ℚ, c ^ 3 = (k : ℚ)) → ∃ m : ℤ, m ^ 3 = k := by
  rintro ⟨c, hc⟩
  have hden : (c.num : ℚ) ^ 3 = (k : ℚ) * (c.den : ℚ) ^ 3 := by
    have hd0 : (c.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr c.pos.ne'
    have hcd : c = (c.num : ℚ) / (c.den : ℚ) := (Rat.num_div_den c).symm
    rw [hcd, div_pow, div_eq_iff (pow_ne_zero 3 hd0)] at hc
    exact hc
  have hint : c.num ^ 3 = k * (c.den : ℤ) ^ 3 := by exact_mod_cast hden
  have hnat_eq : c.num.natAbs ^ 3 = k.natAbs * c.den ^ 3 := by
    have h1 : (c.num ^ 3).natAbs = (k * (c.den : ℤ) ^ 3).natAbs := congrArg Int.natAbs hint
    simpa [Int.natAbs_pow, Int.natAbs_mul] using h1
  have hcop3 : Nat.Coprime (c.den ^ 3) (c.num.natAbs ^ 3) :=
    (Nat.coprime_comm.mp c.reduced).pow 3 3
  have hnat_dvd : c.den ^ 3 ∣ 1 := by
    have hdvd_num : c.den ^ 3 ∣ c.num.natAbs ^ 3 := ⟨k.natAbs, by linarith⟩
    exact hcop3.dvd_of_dvd_mul_left (by simpa using hdvd_num)
  have hden1 : c.den = 1 := by
    by_contra hne
    have h2 : 2 ≤ c.den := by
      have := c.pos
      omega
    have h8 : 8 ≤ c.den ^ 3 := Nat.pow_le_pow_left h2 3
    have hle1 : c.den ^ 3 ≤ 1 := Nat.le_of_dvd (by omega) hnat_dvd
    omega
  refine ⟨c.num, ?_⟩
  rw [hden1] at hint
  simpa using hint

/-- **Degree-Two Polynomial Parametrization Barrier for All Non-Cube Integers**:
For every integer `k` that is not a perfect integer cube (`∀ m : ℤ, m ^ 3 ≠ k`)—including
`k = 2` (showing Lehmer's degree-three family is degree-optimal), `k = 3`, and all seven open
integers below `1000`—no nonconstant rational polynomial family of degree at most `2` can
satisfy `x(t) ^ 3 + y(t) ^ 3 + z(t) ^ 3 = k`. -/
theorem no_quadratic_polynomial_family_for_noncube {k : ℤ}
    (hnoncube : ∀ m : ℤ, m ^ 3 ≠ k)
    {a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : ℚ}
    (h : ∀ t : ℚ, (a₁ * t ^ 2 + b₁ * t + c₁) ^ 3 + (a₂ * t ^ 2 + b₂ * t + c₂) ^ 3 +
      (a₃ * t ^ 2 + b₃ * t + c₃) ^ 3 = (k : ℚ)) :
    a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 ∧ b₁ = 0 ∧ b₂ = 0 ∧ b₃ = 0 := by
  rcases quadratic_polynomial_family_rigidity h with hconst | hrat_cube
  · exact hconst
  · exfalso
    rcases rat_cube_iff_int_cube k hrat_cube with ⟨m, hm⟩
    exact hnoncube m hm

/-- None of the seven open integers below `1000` is a perfect integer cube, so none admits a
nonconstant rational polynomial parameterization of degree at most `2`. -/
theorem no_quadratic_polynomial_family_for_openBelowThousand {n : ℕ}
    (hn : n ∈ OpenBelowThousandSet)
    {a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : ℚ}
    (h : ∀ t : ℚ, (a₁ * t ^ 2 + b₁ * t + c₁) ^ 3 + (a₂ * t ^ 2 + b₂ * t + c₂) ^ 3 +
      (a₃ * t ^ 2 + b₃ * t + c₃) ^ 3 = (n : ℚ)) :
    a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 ∧ b₁ = 0 ∧ b₂ = 0 ∧ b₃ = 0 := by
  have hmod := (all_openBelowThousand_mod_nine_three_or_six.2 n hn).1
  have hnoncube : ∀ m : ℤ, m ^ 3 ≠ (n : ℤ) := by
    intro m hm
    set qm : ℤ := m / 9
    set rm : ℤ := m % 9
    have hlo : 0 ≤ rm := Int.emod_nonneg m (by norm_num)
    have hhi : rm < 9 := Int.emod_lt_of_pos m (by norm_num)
    have hdiv : m = 9 * qm + rm := by omega
    have hring : m ^ 3 = 9 * (qm * (81 * qm ^ 2 + 27 * qm * rm + 3 * rm ^ 2)) + rm ^ 3 := by
      rw [hdiv]; ring
    have hm9 : (m ^ 3) % 9 = (rm ^ 3) % 9 := by omega
    have hcases : (rm ^ 3) % 9 = 0 ∨ (rm ^ 3) % 9 = 1 ∨ (rm ^ 3) % 9 = 8 := by
      rcases (show rm = 0 ∨ rm = 1 ∨ rm = 2 ∨ rm = 3 ∨ rm = 4 ∨ rm = 5 ∨ rm = 6 ∨ rm = 7 ∨ rm = 8 by omega) with
        h | h | h | h | h | h | h | h | h <;> (rw [h]; decide)
    omega
  exact no_quadratic_polynomial_family_for_noncube (k := (n : ℤ)) hnoncube
    (by simpa using h)

end TruthMines.SumOfThreeCubes
