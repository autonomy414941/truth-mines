module

public import TruthMines.Results.WeakTilingSmallIntegerSets.PrimePowerEquidistribution

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.WeakTilingSmallIntegerSets

open scoped BigOperators Classical
open Polynomial

/-! ## 10. Minimal Vanishing Blocks and Two Elementary Cyclotomic Tower Lemmas -/

/-- A subset `B` is `Φ_s`-vanishing with respect to exponent map `e : α → ℕ` if `B` is nonempty
and `Φ_s(X) ∣ ∑_{x ∈ B} X^{e x}` in `ℚ[X]`. -/
def IsVanishingSub {α : Type*} (s : ℕ) (e : α → ℕ) (B : Finset α) : Prop :=
  B.Nonempty ∧ cyclotomic s ℚ ∣ ∑ x ∈ B, (X : ℚ[X]) ^ (e x)

/-- `B` is a minimal `Φ_s`-vanishing block if it is `Φ_s`-vanishing and no proper subset is. -/
def IsMinVanishing {α : Type*} (s : ℕ) (e : α → ℕ) (B : Finset α) : Prop :=
  IsVanishingSub s e B ∧ ∀ B' : Finset α, B' ⊂ B → ¬ IsVanishingSub s e B'

/-- Every finite set `A` with `Φ_s(X) ∣ ∑_{x ∈ A} X^{e x}` partitions into pairwise-disjoint
minimal `Φ_s`-vanishing blocks. -/
lemma exists_minVanishing_partition {α : Type*} (s : ℕ) (e : α → ℕ) (A : Finset α)
    (hdvd : cyclotomic s ℚ ∣ ∑ x ∈ A, (X : ℚ[X]) ^ (e x)) :
    ∃ P : Finset (Finset α),
      (∀ B ∈ P, IsMinVanishing s e B) ∧
      (P : Set (Finset α)).PairwiseDisjoint id ∧
      P.biUnion id = A := by
  suffices h : ∀ n : ℕ, ∀ A : Finset α, A.card = n →
      cyclotomic s ℚ ∣ ∑ x ∈ A, (X : ℚ[X]) ^ (e x) →
      ∃ P : Finset (Finset α),
        (∀ B ∈ P, IsMinVanishing s e B) ∧
        (P : Set (Finset α)).PairwiseDisjoint id ∧
        P.biUnion id = A from h A.card A rfl hdvd
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A hcard hdvdA
    by_cases hAne : A.Nonempty
    · let V : Finset (Finset α) := A.powerset.filter (IsVanishingSub s e)
      have hA_mem : A ∈ V :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl A), ⟨hAne, hdvdA⟩⟩
      obtain ⟨B, hB_mem, hB_min⟩ := Finset.exists_min_image V Finset.card ⟨A, hA_mem⟩
      rcases Finset.mem_filter.mp hB_mem with ⟨hB_pow, hB_van⟩
      have hB_sub : B ⊆ A := Finset.mem_powerset.mp hB_pow
      have hB_minVan : IsMinVanishing s e B := by
        refine ⟨hB_van, fun B' hB'_ssub hB'_van => ?_⟩
        have hB'_subA : B' ⊆ A := hB'_ssub.1.trans hB_sub
        have hB'_mem : B' ∈ V :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB'_subA, hB'_van⟩
        have hle := hB_min B' hB'_mem
        have hlt := Finset.card_lt_card hB'_ssub
        omega
      let A' := A \ B
      have hdisj_BA' : Disjoint B A' := disjoint_sdiff_self_right
      have hunion_BA' : B ∪ A' = A := Finset.union_sdiff_of_subset hB_sub
      have hA'_lt : A'.card < n := by
        have hsum_card : B.card + A'.card = n := by
          rw [← Finset.card_union_of_disjoint hdisj_BA', hunion_BA', hcard]
        have hB_pos : 0 < B.card := hB_van.1.card_pos
        omega
      have hdvdA' : cyclotomic s ℚ ∣ ∑ x ∈ A', (X : ℚ[X]) ^ (e x) := by
        have hsplit : ∑ x ∈ A, (X : ℚ[X]) ^ (e x) =
            (∑ x ∈ B, (X : ℚ[X]) ^ (e x)) + ∑ x ∈ A', (X : ℚ[X]) ^ (e x) := by
          rw [← hunion_BA', Finset.sum_union hdisj_BA']
        have hsub : ∑ x ∈ A', (X : ℚ[X]) ^ (e x) =
            (∑ x ∈ A, (X : ℚ[X]) ^ (e x)) - ∑ x ∈ B, (X : ℚ[X]) ^ (e x) := by
          rw [hsplit]; ring
        rw [hsub]
        exact dvd_sub hdvdA hB_van.2
      obtain ⟨P', hP'_min, hP'_disj, hP'_union⟩ := ih A'.card hA'_lt A' rfl hdvdA'
      have hB_not_mem : B ∉ P' := by
        intro hmem
        have hsub_A' : B ⊆ A' := by
          rw [← hP'_union]
          exact Finset.subset_biUnion_of_mem id hmem
        have hempty : B = ∅ := disjoint_self.mp (hdisj_BA'.mono_right hsub_A')
        exact hB_van.1.ne_empty hempty
      refine ⟨insert B P', ?_, ?_, ?_⟩
      · intro C hC
        rcases Finset.mem_insert.mp hC with rfl | hC'
        · exact hB_minVan
        · exact hP'_min C hC'
      · rw [Finset.coe_insert]
        refine Set.pairwiseDisjoint_insert.mpr ⟨hP'_disj, fun C hC _ => ?_⟩
        have hC_sub : C ⊆ A' := by
          rw [← hP'_union]
          exact Finset.subset_biUnion_of_mem id hC
        exact hdisj_BA'.mono_right hC_sub
      · rw [Finset.biUnion_insert, id, hP'_union, hunion_BA']
    · rw [Finset.not_nonempty_iff_eq_empty] at hAne
      subst hAne
      exact ⟨∅, by simp, by simp, by simp⟩

/-- `X ^ k` is coprime to `Φ_m(X)` in `ℚ[X]` for every `m > 0` and `k : ℕ`. -/
lemma isCoprime_X_pow_cyclotomic_rat {m : ℕ} (hm : 0 < m) (k : ℕ) :
    IsCoprime ((X : ℚ[X]) ^ k) (cyclotomic m ℚ) := by
  have hX_Xm : IsCoprime (X : ℚ[X]) ((X : ℚ[X]) ^ m - 1) := by
    refine ⟨(X : ℚ[X]) ^ (m - 1), -1, ?_⟩
    have hpow : (X : ℚ[X]) * X ^ (m - 1) = X ^ m := by
      rw [← pow_succ', Nat.sub_add_cancel hm]
    calc (X : ℚ[X]) ^ (m - 1) * X + (-1) * ((X : ℚ[X]) ^ m - 1)
        = (X : ℚ[X]) * X ^ (m - 1) - X ^ m + 1 := by ring
      _ = (X : ℚ[X]) ^ m - X ^ m + 1 := by rw [hpow]
      _ = 1 := by ring
  have hdvd : cyclotomic m ℚ ∣ ((X : ℚ[X]) ^ m - 1) := by
    rw [← prod_cyclotomic_eq_X_pow_sub_one hm ℚ]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_refl m, hm.ne'⟩)
  rcases hdvd with ⟨Q, hQ⟩
  rw [hQ] at hX_Xm
  exact (hX_Xm.of_mul_right_left).pow_left

/-- `Φ_m(X)` does not divide `X ^ v - 1` when `0 < v < m`. -/
lemma not_cyclotomic_dvd_X_pow_sub_one_of_lt {m v : ℕ} (hv_pos : 0 < v) (hvm : v < m) :
    ¬ (cyclotomic m ℚ ∣ ((X : ℚ[X]) ^ v - 1)) := by
  have hm_pos : 0 < m := lt_trans hv_pos hvm
  intro hdvd
  have hcop : IsCoprime (cyclotomic m ℚ) ((X : ℚ[X]) ^ v - 1) := by
    rw [← prod_cyclotomic_eq_X_pow_sub_one hv_pos ℚ]
    refine IsCoprime.prod_right (fun d hd => ?_)
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have hd_le : d ≤ v := Nat.le_of_dvd hv_pos (Nat.mem_divisors.mp hd).1
    exact isCoprime_cyclotomic_rat hm_pos hd_pos (by omega)
  have hdvd1 : cyclotomic m ℚ ∣ (1 : ℚ[X]) := by
    rcases hcop with ⟨U, V, hUV⟩
    rw [← hUV]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right hdvd _)
  have hdeg := natDegree_le_of_dvd hdvd1 one_ne_zero
  rw [natDegree_cyclotomic, natDegree_one] at hdeg
  have hphi : 0 < m.totient := Nat.totient_pos.mpr hm_pos
  omega

/-- `Φ_{d * g}(X) ∣ (expand ℚ g) P ↔ Φ_d(X) ∣ P` for any `d > 0`, `g > 0`, and `P ∈ ℚ[X]`. -/
lemma cyclotomic_mul_dvd_expand_iff {d g : ℕ} (hd : 0 < d) (hg : 0 < g) (P : ℚ[X]) :
    cyclotomic (d * g) ℚ ∣ (expand ℚ g) P ↔ cyclotomic d ℚ ∣ P := by
  have hdg_pos : 0 < d * g := Nat.mul_pos hd hg
  -- Step 1: `Φ_{d * g}(X) ∣ (expand ℚ g) (Φ_d(X))`
  have hPhi_dvd : cyclotomic (d * g) ℚ ∣ (expand ℚ g) (cyclotomic d ℚ) := by
    have hexp_Xd : (expand ℚ g) ((X : ℚ[X]) ^ d - 1) = (X : ℚ[X]) ^ (d * g) - 1 := by
      rw [map_sub, map_pow, expand_X, map_one, ← pow_mul, mul_comm g d]
    have hprod_d : (expand ℚ g) ((X : ℚ[X]) ^ d - 1) =
        ∏ k ∈ d.divisors, (expand ℚ g) (cyclotomic k ℚ) := by
      rw [← prod_cyclotomic_eq_X_pow_sub_one hd ℚ, map_prod]
    have hdvd_prod : cyclotomic (d * g) ℚ ∣
        ∏ k ∈ d.divisors, (expand ℚ g) (cyclotomic k ℚ) := by
      rw [← hprod_d, hexp_Xd, ← prod_cyclotomic_eq_X_pow_sub_one hdg_pos ℚ]
      exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_refl _, hdg_pos.ne'⟩)
    have hsplit : d.divisors = insert d (d.divisors.erase d) :=
      (Finset.insert_erase (Nat.mem_divisors.mpr ⟨dvd_refl d, hd.ne'⟩)).symm
    rw [hsplit, Finset.prod_insert (Finset.notMem_erase d _)] at hdvd_prod
    have hcop_rest : IsCoprime (cyclotomic (d * g) ℚ)
        (∏ k ∈ d.divisors.erase d, (expand ℚ g) (cyclotomic k ℚ)) := by
      refine IsCoprime.prod_right (fun k hk => ?_)
      rcases Finset.mem_erase.mp hk with ⟨hk_ne, hk_div⟩
      have hk_pos : 0 < k := Nat.pos_of_mem_divisors hk_div
      have hk_lt : k < d := lt_of_le_of_ne (Nat.le_of_dvd hd (Nat.mem_divisors.mp hk_div).1) hk_ne
      have hkg_pos : 0 < k * g := Nat.mul_pos hk_pos hg
      have hkg_lt : k * g < d * g := Nat.mul_lt_mul_of_pos_right hk_lt hg
      have hdvd_Xkg : (expand ℚ g) (cyclotomic k ℚ) ∣ ((X : ℚ[X]) ^ (k * g) - 1) := by
        have h1 : cyclotomic k ℚ ∣ ((X : ℚ[X]) ^ k - 1) := by
          rw [← prod_cyclotomic_eq_X_pow_sub_one hk_pos ℚ]
          exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_refl k, hk_pos.ne'⟩)
        rcases h1 with ⟨Q, hQ⟩
        refine ⟨(expand ℚ g) Q, ?_⟩
        have h2 := congrArg (expand ℚ g) hQ
        simpa [map_sub, map_pow, expand_X, map_one, ← pow_mul, mul_comm g k, map_mul] using h2
      have hcop_Xkg : IsCoprime (cyclotomic (d * g) ℚ) ((X : ℚ[X]) ^ (k * g) - 1) := by
        rw [← prod_cyclotomic_eq_X_pow_sub_one hkg_pos ℚ]
        refine IsCoprime.prod_right (fun m hm => ?_)
        have hm_pos : 0 < m := Nat.pos_of_mem_divisors hm
        have hm_le : m ≤ k * g := Nat.le_of_dvd hkg_pos (Nat.mem_divisors.mp hm).1
        exact isCoprime_cyclotomic_rat hdg_pos hm_pos (by omega)
      rcases hdvd_Xkg with ⟨Q, hQ⟩
      rw [hQ] at hcop_Xkg
      exact hcop_Xkg.of_mul_right_left
    exact hcop_rest.dvd_of_dvd_mul_right hdvd_prod
  constructor
  · intro hdvd_exp
    by_contra hnot_dvd
    have hirr : Irreducible (cyclotomic d ℚ) := cyclotomic.irreducible_rat hd
    have hcop : IsCoprime (cyclotomic d ℚ) P :=
      (Irreducible.coprime_iff_not_dvd hirr).mpr hnot_dvd
    rcases hcop with ⟨U, V, hUV⟩
    have hexp_UV := congrArg (expand ℚ g) hUV
    simp only [map_add, map_mul, map_one] at hexp_UV
    have hdvd1 : cyclotomic (d * g) ℚ ∣ (1 : ℚ[X]) := by
      rw [← hexp_UV]
      exact dvd_add (dvd_mul_of_dvd_right hPhi_dvd _) (dvd_mul_of_dvd_right hdvd_exp _)
    have hdeg := natDegree_le_of_dvd hdvd1 one_ne_zero
    rw [natDegree_cyclotomic, natDegree_one] at hdeg
    have hphi : 0 < (d * g).totient := Nat.totient_pos.mpr hdg_pos
    omega
  · rintro ⟨Q, rfl⟩
    rw [map_mul]
    exact dvd_mul_of_dvd_left hPhi_dvd _
/-- Helper: reducing `P ∈ ℚ[X]` modulo `Φ_m(X)` (`m > 0`) yields a polynomial of degree `< φ(m)`
congruent to `P` modulo `Φ_m(X)`. -/
lemma modByMonic_cyclotomic_deg_and_dvd {m : ℕ} (_hm : 0 < m) (P : ℚ[X]) :
    (P %ₘ cyclotomic m ℚ = 0 ∨ (P %ₘ cyclotomic m ℚ).natDegree < m.totient) ∧
    cyclotomic m ℚ ∣ (P - P %ₘ cyclotomic m ℚ) := by
  have hmon : (cyclotomic m ℚ).Monic := cyclotomic.monic m ℚ
  refine ⟨?_, ?_⟩
  · by_cases h0 : P %ₘ cyclotomic m ℚ = 0
    · exact Or.inl h0
    · refine Or.inr ?_
      have hlt : (P %ₘ cyclotomic m ℚ).degree < (cyclotomic m ℚ).degree :=
        degree_modByMonic_lt P hmon
      have h1 : (P %ₘ cyclotomic m ℚ).natDegree < (cyclotomic m ℚ).natDegree :=
        (Nat.cast_lt (α := WithBot ℕ)).mp (by
          rwa [degree_eq_natDegree h0, degree_eq_natDegree hmon.ne_zero] at hlt)
      rwa [natDegree_cyclotomic] at h1
  · refine ⟨P /ₘ cyclotomic m ℚ, ?_⟩
    have hdiv : P %ₘ cyclotomic m ℚ + cyclotomic m ℚ * (P /ₘ cyclotomic m ℚ) = P :=
      modByMonic_add_div P (cyclotomic m ℚ)
    calc P - P %ₘ cyclotomic m ℚ
        = (P %ₘ cyclotomic m ℚ + cyclotomic m ℚ * (P /ₘ cyclotomic m ℚ)) -
            P %ₘ cyclotomic m ℚ := by rw [hdiv]
      _ = cyclotomic m ℚ * (P /ₘ cyclotomic m ℚ) := by ring

/-- Helper: `X ^ m - 1` divides `X ^ a - X ^ (a % m)` in `ℚ[X]` for `m > 0`. -/
lemma X_pow_sub_X_pow_mod_dvd_rat {m : ℕ} (a : ℕ) :
    ((X : ℚ[X]) ^ m - 1) ∣ ((X : ℚ[X]) ^ a - (X : ℚ[X]) ^ (a % m)) := by
  have hdm : a % m + m * (a / m) = a := by rw [add_comm]; exact Nat.div_add_mod a m
  have hpow : (X : ℚ[X]) ^ a = X ^ (a % m) * ((X : ℚ[X]) ^ m) ^ (a / m) := by
    rw [← pow_mul, ← pow_add, hdm]
  rcases sub_one_dvd_pow_sub_one ((X : ℚ[X]) ^ m) (a / m) with ⟨Q, hQ⟩
  refine ⟨X ^ (a % m) * Q, ?_⟩
  rw [hpow]
  calc X ^ (a % m) * (X ^ m) ^ (a / m) - X ^ (a % m)
      = X ^ (a % m) * ((X ^ m) ^ (a / m) - 1) := by ring
    _ = (X ^ m - 1) * (X ^ (a % m) * Q) := by rw [hQ]; ring

/-- **Shift & Primitive GCD Reduction**:
Any minimal `Φ_s`-vanishing block `B` (`1 < s`, `x₀ ∈ B`) shifts and scales by
`g = gcd(s, gcd_{x ∈ B} e'(x))` to a primitive minimal `Φ_d`-vanishing block (`d = s / g > 1`)
with `b x₀ = 0`, `b x < d`, and `gcd(d, gcd_{x ∈ B} b x) = 1`. -/
lemma exists_primitive_reduction {α : Type*} {s : ℕ} (hs : 1 < s) {e : α → ℕ}
    {B : Finset α} (hmin : IsMinVanishing s e B) {x₀ : α} (_hx₀ : x₀ ∈ B) :
    ∃ (g d : ℕ) (b : α → ℕ),
      0 < g ∧ 1 < d ∧ d * g = s ∧
      b x₀ = 0 ∧
      (∀ x ∈ B, b x < d) ∧
      (∀ x ∈ B, (e x % s + s - e x₀ % s) % s = g * b x) ∧
      IsMinVanishing d b B ∧
      (∀ p : ℕ, p.Prime → p ∣ d → ∃ x ∈ B, ¬ (p ∣ b x)) := by
  have hs_pos : 0 < s := by omega
  let r₀ := e x₀ % s
  have hr₀_lt : r₀ < s := Nat.mod_lt (e x₀) hs_pos
  let e' : α → ℕ := fun x => (e x % s + s - r₀) % s
  have he'_lt : ∀ x, e' x < s := fun x => Nat.mod_lt _ hs_pos
  have he'_x₀ : e' x₀ = 0 := by
    dsimp [e', r₀]
    have h1 : e x₀ % s + s - e x₀ % s = s := by omega
    rw [h1, Nat.mod_self]
  have he'_add : ∀ x, (e' x + r₀) % s = e x % s := by
    intro x
    dsimp [e']
    have hadd : (e x % s + s - r₀) + r₀ = e x % s + s := by omega
    rw [Nat.mod_add_mod, hadd, Nat.add_mod_right, Nat.mod_mod]
  have hPhi_Xs : cyclotomic s ℚ ∣ ((X : ℚ[X]) ^ s - 1) := by
    rw [← prod_cyclotomic_eq_X_pow_sub_one hs_pos ℚ]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_refl s, hs_pos.ne'⟩)
  have hdvd_shift_iff : ∀ C : Finset α,
      (cyclotomic s ℚ ∣ ∑ x ∈ C, (X : ℚ[X]) ^ (e x)) ↔
      (cyclotomic s ℚ ∣ ∑ x ∈ C, (X : ℚ[X]) ^ (e' x)) := by
    intro C
    have hdiff_Xs : ((X : ℚ[X]) ^ s - 1) ∣
        ((∑ x ∈ C, (X : ℚ[X]) ^ (e' x)) * (X : ℚ[X]) ^ r₀ - ∑ x ∈ C, (X : ℚ[X]) ^ (e x)) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum (fun x _ => ?_)
      rw [← pow_add]
      have h1 := X_pow_sub_X_pow_mod_dvd_rat (m := s) (e' x + r₀)
      have h2 := X_pow_sub_X_pow_mod_dvd_rat (m := s) (e x)
      rw [he'_add x] at h1
      simpa using dvd_sub h1 h2
    have hdiff_Phi := dvd_trans hPhi_Xs hdiff_Xs
    have hcop_Xr : IsCoprime (cyclotomic s ℚ) ((X : ℚ[X]) ^ r₀) :=
      (isCoprime_X_pow_cyclotomic_rat hs_pos r₀).symm
    constructor
    · intro h
      have hmul : cyclotomic s ℚ ∣ (∑ x ∈ C, (X : ℚ[X]) ^ (e' x)) * (X : ℚ[X]) ^ r₀ := by
        simpa using dvd_add hdiff_Phi h
      exact hcop_Xr.dvd_of_dvd_mul_right hmul
    · intro h
      have hmul : cyclotomic s ℚ ∣ (∑ x ∈ C, (X : ℚ[X]) ^ (e' x)) * (X : ℚ[X]) ^ r₀ :=
        dvd_mul_of_dvd_left h _
      simpa using dvd_sub hmul hdiff_Phi
  let g := Nat.gcd s (B.gcd e')
  have hg_dvd_s : g ∣ s := Nat.gcd_dvd_left s (B.gcd e')
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd_s hs_pos
  have hg_dvd_e' : ∀ x ∈ B, g ∣ e' x := fun x hx =>
    dvd_trans (Nat.gcd_dvd_right s (B.gcd e')) (Finset.gcd_dvd hx)
  let d := s / g
  have hdg : d * g = s := Nat.div_mul_cancel hg_dvd_s
  have hd_pos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h0 | hpos
    · rw [h0, zero_mul] at hdg; omega
    · exact hpos
  let b : α → ℕ := fun x => e' x / g
  have hb_mul : ∀ x ∈ B, g * b x = e' x := fun x hx =>
    Nat.mul_div_cancel' (hg_dvd_e' x hx)
  have hb_lt : ∀ x ∈ B, b x < d := by
    intro x hx
    have h1 : g * b x < d * g := by rw [hb_mul x hx, hdg]; exact he'_lt x
    nlinarith
  have hb_x₀ : b x₀ = 0 := by dsimp [b]; rw [he'_x₀, Nat.zero_div]
  have hdvd_scale_iff : ∀ C ⊆ B,
      (cyclotomic s ℚ ∣ ∑ x ∈ C, (X : ℚ[X]) ^ (e x)) ↔
      (cyclotomic d ℚ ∣ ∑ x ∈ C, (X : ℚ[X]) ^ (b x)) := by
    intro C hCB
    rw [hdvd_shift_iff C, ← hdg, ← cyclotomic_mul_dvd_expand_iff hd_pos hg_pos]
    have hexp_eq : (expand ℚ g) (∑ x ∈ C, (X : ℚ[X]) ^ (b x)) =
        ∑ x ∈ C, (X : ℚ[X]) ^ (e' x) := by
      rw [map_sum]
      refine Finset.sum_congr rfl (fun x hx => ?_)
      rw [map_pow, expand_X, ← pow_mul, hb_mul x (hCB hx)]
    rw [hexp_eq]
  have hmin_d : IsMinVanishing d b B := by
    refine ⟨⟨hmin.1.1, (hdvd_scale_iff B (Finset.Subset.refl B)).mp hmin.1.2⟩, ?_⟩
    intro B' hB'_ssub hB'_van
    exact hmin.2 B' hB'_ssub ⟨hB'_van.1, (hdvd_scale_iff B' hB'_ssub.1).mpr hB'_van.2⟩
  have hd_gt1 : 1 < d := by
    by_contra hle1
    have hd1 : d = 1 := by omega
    have hb0 : ∀ x ∈ B, b x = 0 := by
      intro x hx; have := hb_lt x hx; omega
    have hsum_const : ∑ x ∈ B, (X : ℚ[X]) ^ (b x) = C (B.card : ℚ) := by
      calc ∑ x ∈ B, (X : ℚ[X]) ^ (b x)
          = ∑ _x ∈ B, (1 : ℚ[X]) := Finset.sum_congr rfl (fun x hx => by rw [hb0 x hx, pow_zero])
        _ = C (B.card : ℚ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, map_natCast]
    have hdvd_const : cyclotomic d ℚ ∣ C (B.card : ℚ) := by
      rw [← hsum_const]; exact hmin_d.1.2
    have hC_ne0 : (C (B.card : ℚ) : ℚ[X]) ≠ 0 := by
      rw [Ne, C_eq_zero, Nat.cast_eq_zero]
      exact hmin.1.1.card_pos.ne'
    have hdeg := natDegree_le_of_dvd hdvd_const hC_ne0
    rw [natDegree_cyclotomic, natDegree_C] at hdeg
    have hphi : 0 < d.totient := Nat.totient_pos.mpr hd_pos
    omega
  have hprim : ∀ p : ℕ, p.Prime → p ∣ d → ∃ x ∈ B, ¬ (p ∣ b x) := by
    intro p hp hp_d
    by_contra hall
    push Not at hall
    have hgp_s : g * p ∣ s := by
      rcases hp_d with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [← hdg, hk]; ring
    have hgp_gcd : g * p ∣ B.gcd e' := by
      refine Finset.dvd_gcd (fun x hx => ?_)
      rcases hall x hx with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [← hb_mul x hx, hk]; ring
    have hgp_g : g * p ∣ g := Nat.dvd_gcd hgp_s hgp_gcd
    have hle := Nat.le_of_dvd hg_pos hgp_g
    have hp2 : 2 ≤ p := hp.two_le
    nlinarith
  exact ⟨g, d, b, hg_pos, hd_gt1, hdg, hb_x₀, hb_lt, fun x hx => (hb_mul x hx).symm, hmin_d, hprim⟩

/-- **Tower Lemma 1 (`d` is squarefree)**:
In a primitive minimal `Φ_d`-vanishing block `B` (`1 < d`, `b x₀ = 0`), no prime square divides `d`. -/
lemma cyclotomic_squarefree_reduction {α : Type*} {d : ℕ} (hd : 1 < d) {b : α → ℕ}
    {B : Finset α} (hmin : IsMinVanishing d b B)
    {x₀ : α} (hx₀ : x₀ ∈ B) (hb_x₀ : b x₀ = 0)
    (hprim : ∀ p : ℕ, p.Prime → p ∣ d → ∃ x ∈ B, ¬ (p ∣ b x)) :
    ∀ p : ℕ, p.Prime → ¬ (p * p ∣ d) := by
  intro p hp hpp_dvd
  have hp_dvd_d : p ∣ d := dvd_trans (dvd_mul_left p p) hpp_dvd
  let m := d / p
  have hmp : m * p = d := Nat.div_mul_cancel hp_dvd_d
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · rw [h0, zero_mul] at hmp; omega
    · exact hpos
  have hp_dvd_m : p ∣ m := by
    rcases hpp_dvd with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h1 : m * p = (p * k) * p := by rw [hmp, hk]; ring
    exact Nat.eq_of_mul_eq_mul_right hp.pos h1
  -- `Φ_d(Y) = (expand ℚ p) (Φ_m(Y))` because `p ∣ m` and `d = m * p`
  have hPhi_exp : (expand ℚ p) (cyclotomic m ℚ) = cyclotomic d ℚ := by
    rw [← hmp, cyclotomic_expand_eq_cyclotomic hp hp_dvd_m ℚ]
  let Bu (u : ℕ) : Finset α := B.filter (fun x => b x % p = u)
  let Pu (u : ℕ) : ℚ[X] := ∑ x ∈ Bu u, (X : ℚ[X]) ^ (b x / p)
  have hslice_eq : ∀ u : ℕ, (X : ℚ[X]) ^ u * (expand ℚ p) (Pu u) =
      ∑ x ∈ Bu u, (X : ℚ[X]) ^ (b x) := by
    intro u
    dsimp [Pu]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    have hmod : b x % p = u := (Finset.mem_filter.mp hx).2
    rw [map_pow, expand_X, ← pow_mul, ← pow_add, ← hmod, Nat.mod_add_div]
  have hsum_B : ∑ x ∈ B, (X : ℚ[X]) ^ (b x) =
      ∑ u ∈ Finset.range p, (X : ℚ[X]) ^ u * (expand ℚ p) (Pu u) := by
    simp_rw [hslice_eq]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x => b x % p)
      (fun x _ => Finset.mem_range.mpr (Nat.mod_lt (b x) hp.pos))]
  let Ru (u : ℕ) : ℚ[X] := Pu u %ₘ cyclotomic m ℚ
  have hRu_deg : ∀ u ∈ Finset.range p, Ru u = 0 ∨ (Ru u).natDegree < m.totient :=
    fun u _ => (modByMonic_cyclotomic_deg_and_dvd hm_pos (Pu u)).1
  have hdvd_Ru : (expand ℚ p) (cyclotomic m ℚ) ∣
      ∑ u ∈ Finset.range p, (X : ℚ[X]) ^ u * (expand ℚ p) (Ru u) := by
    have hdvd_Pu : (expand ℚ p) (cyclotomic m ℚ) ∣
        ∑ u ∈ Finset.range p, (X : ℚ[X]) ^ u * (expand ℚ p) (Pu u) := by
      rw [hPhi_exp, ← hsum_B]; exact hmin.1.2
    have hdiff : (expand ℚ p) (cyclotomic m ℚ) ∣
        (∑ u ∈ Finset.range p, (X : ℚ[X]) ^ u * (expand ℚ p) (Pu u) -
         ∑ u ∈ Finset.range p, (X : ℚ[X]) ^ u * (expand ℚ p) (Ru u)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.dvd_sum (fun u _ => ?_)
      rw [← mul_sub, ← map_sub]
      refine dvd_mul_of_dvd_right ?_ _
      rcases (modByMonic_cyclotomic_deg_and_dvd hm_pos (Pu u)).2 with ⟨Q, hQ⟩
      exact ⟨(expand ℚ p) Q, by rw [hQ, map_mul]⟩
    simpa using dvd_sub hdvd_Pu hdiff
  have hall0 := expand_cyclotomic_dvd_slices_eq_zero hm_pos hp.pos Ru hRu_deg hdvd_Ru
  obtain ⟨x₁, hx₁, hnot_dvd_x₁⟩ := hprim p hp hp_dvd_d
  let u₁ := b x₁ % p
  have hu₁_lt : u₁ < p := Nat.mod_lt (b x₁) hp.pos
  have hu₁_ne0 : u₁ ≠ 0 := fun h => hnot_dvd_x₁ (Nat.dvd_of_mod_eq_zero h)
  have hRu₁ : Pu u₁ %ₘ cyclotomic m ℚ = 0 := hall0 u₁ (Finset.mem_range.mpr hu₁_lt)
  have hPhi_m_Pu₁ : cyclotomic m ℚ ∣ Pu u₁ :=
    (modByMonic_eq_zero_iff_dvd (cyclotomic.monic m ℚ)).mp hRu₁
  have hPhi_d_Bu₁ : cyclotomic d ℚ ∣ ∑ x ∈ Bu u₁, (X : ℚ[X]) ^ (b x) := by
    rw [← hslice_eq u₁, ← hPhi_exp]
    rcases hPhi_m_Pu₁ with ⟨Q, hQ⟩
    exact dvd_mul_of_dvd_right ⟨(expand ℚ p) Q, by rw [hQ, map_mul]⟩ _
  have hBu₁_ne : (Bu u₁).Nonempty := ⟨x₁, Finset.mem_filter.mpr ⟨hx₁, rfl⟩⟩
  have hBu₁_ssub : Bu u₁ ⊂ B := by
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ B)]
    refine ⟨x₀, hx₀, ?_⟩
    simp only [Finset.mem_filter, hb_x₀, Nat.zero_mod]
    rintro ⟨-, h0⟩
    exact hu₁_ne0 h0.symm
  exact hmin.2 (Bu u₁) hBu₁_ssub ⟨hBu₁_ne, hPhi_d_Bu₁⟩

/-! ## 11. Tower Lemma 2: Polynomial Slice Congruence & Prime Elimination -/

/-- Multiplication by `m` (`¬ p ∣ m`, `p` prime) permutes `Finset.range p` modulo `p`. -/
lemma mul_mod_prime_inj {p m : ℕ} (hp : p.Prime) (hnot : ¬ (p ∣ m))
    {u₁ u₂ : ℕ} (hu₁ : u₁ < p) (hu₂ : u₂ < p)
    (heq : (u₁ * m) % p = (u₂ * m) % p) : u₁ = u₂ := by
  have : Fact p.Prime := ⟨hp⟩
  have hm0 : (m : ZMod p) ≠ 0 := by
    intro h0
    have hz : ((m : ℤ) : ZMod p) = 0 := by simpa using h0
    exact hnot (Int.ofNat_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd (m : ℤ) p).mp hz))
  have hz : (((u₁ * m) % p : ℕ) : ZMod p) = (((u₂ * m) % p : ℕ) : ZMod p) := by
    rw [heq]
  simp only [ZMod.natCast_mod, Nat.cast_mul] at hz
  have hu_z : (u₁ : ZMod p) = (u₂ : ZMod p) := mul_right_cancel₀ hm0 hz
  have hval := congrArg ZMod.val hu_z
  rwa [ZMod.val_natCast_of_lt hu₁, ZMod.val_natCast_of_lt hu₂] at hval

/-- **Tower Lemma 2 (Pure Polynomial Form)**:
If `m > 0`, `p` is prime with `¬ (p ∣ m)`, and `Φ_{m * p}(X) ∣ ∑_{u < p} X^{u * m} * expand p (Q u)`
in `ℚ[X]`, then all `p` remainders `Q u %ₘ Φ_m(X)` (`u < p`) are equal. -/
lemma cyclotomic_coprime_prime_slices_congr {m p : ℕ} (hm : 0 < m) (hp : p.Prime) (hnot : ¬ (p ∣ m))
    (Q : ℕ → ℚ[X])
    (hdvd : cyclotomic (m * p) ℚ ∣
      ∑ u ∈ Finset.range p, (X : ℚ[X]) ^ (u * m) * (expand ℚ p) (Q u)) :
    ∀ u < p, ∀ w < p, Q u %ₘ cyclotomic m ℚ = Q w %ₘ cyclotomic m ℚ := by
  have : Fact p.Prime := ⟨hp⟩
  have hmp_pos : 0 < m * p := Nat.mul_pos hm hp.pos
  have hphi_pos : 0 < m.totient := Nat.totient_pos.mpr hm
  -- `expand p Φ_m = Φ_{m * p} * Φ_m`
  have hexp_Phi : (expand ℚ p) (cyclotomic m ℚ) = cyclotomic (m * p) ℚ * cyclotomic m ℚ :=
    cyclotomic_expand_eq_cyclotomic_mul hp hnot ℚ
  have hPhi_mp_dvd_exp : cyclotomic (m * p) ℚ ∣ (expand ℚ p) (cyclotomic m ℚ) := by
    rw [hexp_Phi]; exact dvd_mul_right _ _
  let R (u : ℕ) : ℚ[X] := Q u %ₘ cyclotomic m ℚ
  have hR_deg : ∀ u : ℕ, (R u).natDegree ≤ m.totient - 1 := by
    intro u
    dsimp [R]
    rcases (modByMonic_cyclotomic_deg_and_dvd hm (Q u)).1 with h0 | hlt
    · rw [h0]; simp
    · omega
  have hdvd_R : cyclotomic (m * p) ℚ ∣
      ∑ u ∈ Finset.range p, (X : ℚ[X]) ^ (u * m) * (expand ℚ p) (R u) := by
    have hdiff : cyclotomic (m * p) ℚ ∣
        (∑ u ∈ Finset.range p, (X : ℚ[X]) ^ (u * m) * (expand ℚ p) (Q u) -
         ∑ u ∈ Finset.range p, (X : ℚ[X]) ^ (u * m) * (expand ℚ p) (R u)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.dvd_sum (fun u _ => ?_)
      rw [← mul_sub, ← map_sub]
      refine dvd_mul_of_dvd_right ?_ _
      rcases (modByMonic_cyclotomic_deg_and_dvd hm (Q u)).2 with ⟨K, hK⟩
      exact dvd_trans hPhi_mp_dvd_exp ⟨(expand ℚ p) K, by rw [hK, map_mul]⟩
    simpa using dvd_sub hdvd hdiff
  let Rbar : ℚ[X] := C (p : ℚ)⁻¹ * ∑ w ∈ Finset.range p, R w
  have hRbar_deg : Rbar.natDegree ≤ m.totient - 1 := by
    dsimp [Rbar]
    refine (natDegree_C_mul_le _ _).trans ?_
    refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    exact ⟨Nat.zero_le _, fun w _ => hR_deg w⟩
  let D (u : ℕ) : ℚ[X] := R u - Rbar
  have hD_deg : ∀ u : ℕ, (D u).natDegree ≤ m.totient - 1 := fun u =>
    (natDegree_sub_le (R u) Rbar).trans (max_le (hR_deg u) hRbar_deg)
  have hD_sum0 : ∑ u ∈ Finset.range p, D u = 0 := by
    dsimp [D, Rbar]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hC : (p : ℚ[X]) * C (p : ℚ)⁻¹ = 1 := by
      rw [← map_natCast C p, ← C_mul, mul_inv_cancel₀ hp0, C_1]
    rw [← mul_assoc, hC, one_mul, sub_self]
  set F : ℚ[X] := ∑ u ∈ Finset.range p, (X : ℚ[X]) ^ (u * m) * (expand ℚ p) (D u) with hF_def
  -- Show `Φ_{m * p}(X) ∣ F`
  have hPhi_mp_F : cyclotomic (m * p) ℚ ∣ F := by
    have hdiff_F : (∑ u ∈ Finset.range p, (X : ℚ[X]) ^ (u * m) * (expand ℚ p) (R u)) - F =
        (expand ℚ m) (cyclotomic p ℚ) * (expand ℚ p) Rbar := by
      rw [hF_def, ← Finset.sum_sub_distrib]
      have h1 : ∀ u ∈ Finset.range p,
          (X : ℚ[X]) ^ (u * m) * (expand ℚ p) (R u) -
            (X : ℚ[X]) ^ (u * m) * (expand ℚ p) (D u) =
            (X : ℚ[X]) ^ (u * m) * (expand ℚ p) Rbar := by
        intro u _
        dsimp [D]
        rw [map_sub]
        ring
      rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, cyclotomic_prime ℚ p, map_sum]
      congr 1
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [map_pow, expand_X, ← pow_mul, mul_comm m u]
    have hdvd_p_exp : cyclotomic (m * p) ℚ ∣ (expand ℚ m) (cyclotomic p ℚ) := by
      rw [mul_comm m p]
      exact (cyclotomic_mul_dvd_expand_iff hp.pos hm (cyclotomic p ℚ)).mpr (dvd_refl _)
    have hdvd_diff : cyclotomic (m * p) ℚ ∣
        ((∑ u ∈ Finset.range p, (X : ℚ[X]) ^ (u * m) * (expand ℚ p) (R u)) - F) := by
      rw [hdiff_F]
      exact dvd_mul_of_dvd_left hdvd_p_exp _
    simpa using dvd_sub hdvd_R hdvd_diff
  -- Show `Φ_m(X) ∣ F`
  have hPhi_m_F : cyclotomic m ℚ ∣ F := by
    have hPhi_m_Xm : cyclotomic m ℚ ∣ ((X : ℚ[X]) ^ m - 1) := by
      rw [← prod_cyclotomic_eq_X_pow_sub_one hm ℚ]
      exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_refl m, hm.ne'⟩)
    have hXm_F : ((X : ℚ[X]) ^ m - 1) ∣
        (F - ∑ u ∈ Finset.range p, (expand ℚ p) (D u)) := by
      rw [hF_def, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum (fun u _ => ?_)
      have h1 : (X : ℚ[X]) ^ (u * m) * (expand ℚ p) (D u) - (expand ℚ p) (D u) =
          (((X : ℚ[X]) ^ m) ^ u - 1) * (expand ℚ p) (D u) := by
        rw [← pow_mul, mul_comm m u]; ring
      rw [h1]
      exact dvd_mul_of_dvd_left (sub_one_dvd_pow_sub_one ((X : ℚ[X]) ^ m) u) _
    have hsum_exp0 : ∑ u ∈ Finset.range p, (expand ℚ p) (D u) = 0 := by
      rw [← map_sum, hD_sum0, map_zero]
    rw [hsum_exp0, sub_zero] at hXm_F
    exact dvd_trans hPhi_m_Xm hXm_F
  -- Combine via coprimality: `(expand ℚ p) (cyclotomic m ℚ) ∣ F`
  have hmp_ne_m : m * p ≠ m := by
    have hp2 := hp.two_le; nlinarith
  have hexp_dvd_F : (expand ℚ p) (cyclotomic m ℚ) ∣ F := by
    rw [hexp_Phi]
    exact (isCoprime_cyclotomic_rat hmp_pos hm hmp_ne_m).mul_dvd hPhi_mp_F hPhi_m_F
  -- Reindex `F` by `r = (u * m) % p ∈ Finset.range p` using inverse `σ r` in `ZMod p`
  have hm_z0 : (m : ZMod p) ≠ 0 := by
    intro h0
    have hz : ((m : ℤ) : ZMod p) = 0 := by simpa using h0
    exact hnot (Int.ofNat_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd (m : ℤ) p).mp hz))
  let σ (r : ℕ) : ℕ := ((r : ZMod p) * (m : ZMod p)⁻¹).val
  have hσ_lt : ∀ r : ℕ, σ r < p := fun r => ZMod.val_lt _
  have hσ_mod : ∀ r < p, (σ r * m) % p = r := by
    intro r hr
    have hz : (((σ r * m) % p : ℕ) : ZMod p) = (r : ZMod p) := by
      rw [ZMod.natCast_mod, Nat.cast_mul]
      dsimp [σ]
      rw [ZMod.natCast_zmod_val, inv_mul_cancel_right₀ hm_z0]
    have hv := congrArg ZMod.val hz
    rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ hp.pos), ZMod.val_natCast_of_lt hr] at hv
  have hσ_left : ∀ u < p, σ ((u * m) % p) = u := by
    intro u hu
    apply mul_mod_prime_inj hp hnot (hσ_lt _) hu
    exact hσ_mod ((u * m) % p) (Nat.mod_lt _ hp.pos)
  let H (r : ℕ) : ℚ[X] := (X : ℚ[X]) ^ ((σ r * m) / p) * D (σ r)
  have hF_reindex : F = ∑ r ∈ Finset.range p, (X : ℚ[X]) ^ r * (expand ℚ p) (H r) := by
    rw [hF_def]
    refine Finset.sum_bij (fun u _ => (u * m) % p) ?_ ?_ ?_ ?_
    · intro u _; exact Finset.mem_range.mpr (Nat.mod_lt _ hp.pos)
    · intro u₁ hu₁ u₂ hu₂ heq
      exact mul_mod_prime_inj hp hnot (Finset.mem_range.mp hu₁) (Finset.mem_range.mp hu₂) heq
    · intro r hr
      exact ⟨σ r, Finset.mem_range.mpr (hσ_lt r), hσ_mod r (Finset.mem_range.mp hr)⟩
    · intro u hu
      have hu_lt : u < p := Finset.mem_range.mp hu
      dsimp [H]
      rw [hσ_left u hu_lt, map_mul, map_pow, expand_X, ← pow_mul, ← mul_assoc, ← pow_add,
          Nat.mod_add_div]
  let T (r : ℕ) : ℚ[X] := H r %ₘ cyclotomic m ℚ
  have hT_deg : ∀ r ∈ Finset.range p, T r = 0 ∨ (T r).natDegree < m.totient :=
    fun r _ => (modByMonic_cyclotomic_deg_and_dvd hm (H r)).1
  have hdvd_T : (expand ℚ p) (cyclotomic m ℚ) ∣
      ∑ r ∈ Finset.range p, (X : ℚ[X]) ^ r * (expand ℚ p) (T r) := by
    rw [hF_reindex] at hexp_dvd_F
    have hdiff_T : (expand ℚ p) (cyclotomic m ℚ) ∣
        (∑ r ∈ Finset.range p, (X : ℚ[X]) ^ r * (expand ℚ p) (H r) -
         ∑ r ∈ Finset.range p, (X : ℚ[X]) ^ r * (expand ℚ p) (T r)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.dvd_sum (fun r _ => ?_)
      rw [← mul_sub, ← map_sub]
      refine dvd_mul_of_dvd_right ?_ _
      rcases (modByMonic_cyclotomic_deg_and_dvd hm (H r)).2 with ⟨K, hK⟩
      exact ⟨(expand ℚ p) K, by rw [hK, map_mul]⟩
    simpa using dvd_sub hexp_dvd_F hdiff_T
  have hT_zero := expand_cyclotomic_dvd_slices_eq_zero hm hp.pos T hT_deg hdvd_T
  have hD_zero : ∀ u < p, D u = 0 := by
    intro u hu
    let r := (u * m) % p
    have hr_lt : r < p := Nat.mod_lt _ hp.pos
    have hTr : H r %ₘ cyclotomic m ℚ = 0 := hT_zero r (Finset.mem_range.mpr hr_lt)
    have hPhi_Hr : cyclotomic m ℚ ∣ H r :=
      (modByMonic_eq_zero_iff_dvd (cyclotomic.monic m ℚ)).mp hTr
    dsimp [H] at hPhi_Hr
    rw [hσ_left u hu] at hPhi_Hr
    have hPhi_Du : cyclotomic m ℚ ∣ D u :=
      (isCoprime_X_pow_cyclotomic_rat hm ((u * m) / p)).symm.dvd_of_dvd_mul_left hPhi_Hr
    by_contra hDu_ne
    have hle := natDegree_le_of_dvd hPhi_Du hDu_ne
    rw [natDegree_cyclotomic] at hle
    have hdeg_u := hD_deg u
    omega
  intro u hu w hw
  have hRu : R u = Rbar := sub_eq_zero.mp (hD_zero u hu)
  have hRw : R w = Rbar := sub_eq_zero.mp (hD_zero w hw)
  exact hRu.trans hRw.symm
/-! ## 12. CRT Slice Decomposition & Classification Reduction (`d = 7` or `d ∣ 30`) -/

/-- CRT map `(u, v) ↦ (u * m + v * p) % (m * p)` is injective on `range p ×ˢ range m`
when `m > 0`, `p` is prime, and `¬ (p ∣ m)`. -/
lemma crt_pair_inj {m p : ℕ} (hm : 0 < m) (hp : p.Prime) (hnot : ¬ (p ∣ m))
    {u₁ v₁ u₂ v₂ : ℕ} (hu₁ : u₁ < p) (hv₁ : v₁ < m) (hu₂ : u₂ < p) (hv₂ : v₂ < m)
    (heq : (u₁ * m + v₁ * p) % (m * p) = (u₂ * m + v₂ * p) % (m * p)) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  have hmod_p : (u₁ * m) % p = (u₂ * m) % p := by
    have h1 := congrArg (· % p) heq
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_left p m), Nat.mod_mod_of_dvd _ (dvd_mul_left p m),
        Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at h1
    exact h1
  have hu_eq : u₁ = u₂ := mul_mod_prime_inj hp hnot hu₁ hu₂ hmod_p
  subst hu_eq
  refine ⟨rfl, ?_⟩
  have hmp_pos : 0 < m * p := Nat.mul_pos hm hp.pos
  have : NeZero (m * p) := ⟨hmp_pos.ne'⟩
  have hz : (((u₁ * m + v₁ * p) % (m * p) : ℕ) : ZMod (m * p)) =
      (((u₁ * m + v₂ * p) % (m * p) : ℕ) : ZMod (m * p)) := by
    rw [heq]
  simp only [ZMod.natCast_mod, Nat.cast_add] at hz
  have hv_z : ((v₁ * p : ℕ) : ZMod (m * p)) = ((v₂ * p : ℕ) : ZMod (m * p)) :=
    add_left_cancel hz
  have hv_val := congrArg ZMod.val hv_z
  rw [ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_right hv₁ hp.pos),
      ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_right hv₂ hp.pos)] at hv_val
  exact Nat.eq_of_mul_eq_mul_right hp.pos hv_val

/-- CRT map `(u, v) ↦ (u * m + v * p) % (m * p)` surjects `range p ×ˢ range m` onto `range (m * p)`. -/
lemma crt_pair_surj {m p : ℕ} (hm : 0 < m) (hp : p.Prime) (hnot : ¬ (p ∣ m))
    {c : ℕ} (hc : c < m * p) :
    ∃ u < p, ∃ v < m, (u * m + v * p) % (m * p) = c := by
  have hmp_pos : 0 < m * p := Nat.mul_pos hm hp.pos
  let S := Finset.range p ×ˢ Finset.range m
  let f : ℕ × ℕ → ℕ := fun uv => (uv.1 * m + uv.2 * p) % (m * p)
  have hsub : S.image f ⊆ Finset.range (m * p) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨uv, -, rfl⟩
    exact Finset.mem_range.mpr (Nat.mod_lt _ hmp_pos)
  have hinj : Set.InjOn f (S : Set (ℕ × ℕ)) := by
    rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range] at h₁ h₂
    rcases crt_pair_inj hm hp hnot h₁.1 h₁.2 h₂.1 h₂.2 heq with ⟨rfl, rfl⟩
    rfl
  have hcard : (S.image f).card = (Finset.range (m * p)).card := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range,
        Finset.card_range, Finset.card_range, mul_comm]
  have himg_eq : S.image f = Finset.range (m * p) :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hc_mem : c ∈ S.image f := by rw [himg_eq]; exact Finset.mem_range.mpr hc
  rcases Finset.mem_image.mp hc_mem with ⟨⟨u, v⟩, huv, hfc⟩
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at huv
  exact ⟨u, huv.1, v, huv.2, hfc⟩

/-- `u`-th CRT slice of `B` at `(m, p)`: elements `x ∈ B` with `b x % p = (u * m) % p`. -/
def crtSlice {α : Type*} (B : Finset α) (b : α → ℕ) (m p u : ℕ) : Finset α :=
  B.filter (fun x => b x % p = (u * m) % p)

/-- `u`-th CRT slice polynomial `Q_u(Z) = ∑_{v < m} |{x ∈ B : b x = (u m + v p) % (m p)}| Z^v`. -/
noncomputable def crtSlicePoly {α : Type*} (B : Finset α) (b : α → ℕ) (m p u : ℕ) : ℚ[X] :=
  ∑ v ∈ Finset.range m,
    C ((B.filter (fun x => b x = (u * m + v * p) % (m * p))).card : ℚ) * (X : ℚ[X]) ^ v

/-- Key identities for `crtSlice` and `crtSlicePoly`. -/
lemma crtSlice_properties {α : Type*} {B : Finset α} {b : α → ℕ} {m p : ℕ}
    (hm : 0 < m) (hp : p.Prime) (hnot : ¬ (p ∣ m))
    (hb_lt : ∀ x ∈ B, b x < m * p) :
    ((Finset.range p : Set ℕ).PairwiseDisjoint (crtSlice B b m p)) ∧
    ((Finset.range p).biUnion (crtSlice B b m p) = B) ∧
    (∀ u < p, ((X : ℚ[X]) ^ (m * p) - 1) ∣
      ((X : ℚ[X]) ^ (u * m) * (expand ℚ p) (crtSlicePoly B b m p u) -
        ∑ x ∈ crtSlice B b m p u, (X : ℚ[X]) ^ (b x))) ∧
    (((X : ℚ[X]) ^ (m * p) - 1) ∣
      (∑ u ∈ Finset.range p, (X : ℚ[X]) ^ (u * m) * (expand ℚ p) (crtSlicePoly B b m p u) -
        ∑ x ∈ B, (X : ℚ[X]) ^ (b x))) := by
  have hdisj : (Finset.range p : Set ℕ).PairwiseDisjoint (crtSlice B b m p) := by
    intro u₁ hu₁ u₂ hu₂ hne
    rw [Finset.mem_coe, Finset.mem_range] at hu₁ hu₂
    change Disjoint (crtSlice B b m p u₁) (crtSlice B b m p u₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have h1 := (Finset.mem_filter.mp hx₁).2
    have h2 := (Finset.mem_filter.mp hx₂).2
    exact hne (mul_mod_prime_inj hp hnot hu₁ hu₂ (h1.symm.trans h2))
  have hunion : (Finset.range p).biUnion (crtSlice B b m p) = B := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_range, crtSlice, Finset.mem_filter]
    constructor
    · rintro ⟨u, -, hx, -⟩; exact hx
    · intro hx
      obtain ⟨u, hu, v, -, huv⟩ := crt_pair_surj hm hp hnot (hb_lt x hx)
      refine ⟨u, hu, hx, ?_⟩
      rw [← huv, Nat.mod_mod_of_dvd _ (dvd_mul_left p m), Nat.add_mul_mod_self_right]
  have hslice_mod : ∀ u < p, ((X : ℚ[X]) ^ (m * p) - 1) ∣
      ((X : ℚ[X]) ^ (u * m) * (expand ℚ p) (crtSlicePoly B b m p u) -
        ∑ x ∈ crtSlice B b m p u, (X : ℚ[X]) ^ (b x)) := by
    intro u hu
    -- First partition `crtSlice B b m p u` by `v < m` where `b x = (u * m + v * p) % (m * p)`
    let cell (v : ℕ) : Finset α := B.filter (fun x => b x = (u * m + v * p) % (m * p))
    have hcell_disj : (Finset.range m : Set ℕ).PairwiseDisjoint cell := by
      intro v₁ hv₁ v₂ hv₂ hne
      rw [Finset.mem_coe, Finset.mem_range] at hv₁ hv₂
      change Disjoint (cell v₁) (cell v₂)
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      have heq := (Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2
      exact hne (crt_pair_inj hm hp hnot hu hv₁ hu hv₂ heq).2
    have hcell_union : (Finset.range m).biUnion cell = crtSlice B b m p u := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_range, cell, crtSlice, Finset.mem_filter]
      constructor
      · rintro ⟨v, -, hx, hbx⟩
        refine ⟨hx, ?_⟩
        rw [hbx, Nat.mod_mod_of_dvd _ (dvd_mul_left p m), Nat.add_mul_mod_self_right]
      · rintro ⟨hx, hmod⟩
        obtain ⟨u', hu', v, hv, huv⟩ := crt_pair_surj hm hp hnot (hb_lt x hx)
        have hmod' : (u' * m) % p = (u * m) % p := by
          have h1 := congrArg (· % p) huv
          rw [Nat.mod_mod_of_dvd _ (dvd_mul_left p m), Nat.add_mul_mod_self_right] at h1
          exact h1.trans hmod
        have hu_eq : u' = u := mul_mod_prime_inj hp hnot hu' hu hmod'
        rw [hu_eq] at huv
        exact ⟨v, hv, hx, huv.symm⟩
    have hsum_slice : ∑ x ∈ crtSlice B b m p u, (X : ℚ[X]) ^ (b x) =
        ∑ v ∈ Finset.range m,
          C ((cell v).card : ℚ) * (X : ℚ[X]) ^ ((u * m + v * p) % (m * p)) := by
      rw [← hcell_union, Finset.sum_biUnion hcell_disj]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      have h1 : ∑ x ∈ cell v, (X : ℚ[X]) ^ (b x) =
          ∑ _x ∈ cell v, (X : ℚ[X]) ^ ((u * m + v * p) % (m * p)) :=
        Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2])
      rw [h1, Finset.sum_const, nsmul_eq_mul, map_natCast]
    have hpoly_exp : (X : ℚ[X]) ^ (u * m) * (expand ℚ p) (crtSlicePoly B b m p u) =
        ∑ v ∈ Finset.range m, C ((cell v).card : ℚ) * (X : ℚ[X]) ^ (u * m + v * p) := by
      dsimp [crtSlicePoly, cell]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [map_mul, expand_C, map_pow, expand_X, ← pow_mul, mul_comm p v,
          ← mul_assoc, mul_comm (X ^ (u * m)) (C _), mul_assoc, ← pow_add]
    rw [hpoly_exp, hsum_slice, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum (fun v _ => ?_)
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (X_pow_sub_X_pow_mod_dvd_rat (u * m + v * p)) _
  have htotal_mod : ((X : ℚ[X]) ^ (m * p) - 1) ∣
      (∑ u ∈ Finset.range p, (X : ℚ[X]) ^ (u * m) * (expand ℚ p) (crtSlicePoly B b m p u) -
        ∑ x ∈ B, (X : ℚ[X]) ^ (b x)) := by
    have hB_sum : ∑ x ∈ B, (X : ℚ[X]) ^ (b x) =
        ∑ u ∈ Finset.range p, ∑ x ∈ crtSlice B b m p u, (X : ℚ[X]) ^ (b x) := by
      conv_lhs => rw [← hunion]
      rw [Finset.sum_biUnion hdisj]
    rw [hB_sum, ← Finset.sum_sub_distrib]
    exact Finset.dvd_sum (fun u hu => hslice_mod u (Finset.mem_range.mp hu))
  exact ⟨hdisj, hunion, hslice_mod, htotal_mod⟩

/-- **Tower Lemma 2 for Minimal Vanishing Blocks**:
Suppose `B` is a minimal `Φ_{m * p}`-vanishing block (`m > 0`, `p` prime, `¬ p ∣ m`) with
`b x₀ = 0` (`x₀ ∈ B`) and `∀ x ∈ B, b x < m * p`.
1. All `p` CRT slice polynomials have equal remainder mod `Φ_m`.
2. If `∃ x₁ ∈ B, ¬ (p ∣ b x₁)`, then that common remainder is nonzero, every CRT slice
   `u < p` is nonempty, and `p ≤ B.card`.
3. Moreover, if `∃ x₁ ∈ B, ¬ (p ∣ b x₁)` and `B.card = p`, then `m ∣ b x` for all `x ∈ B`
   (and when `m = 1`, `B.image b = Finset.range p`). -/
lemma minVanishing_coprime_prime_slices {α : Type*} {B : Finset α} {b : α → ℕ} {m p : ℕ}
    (hm : 0 < m) (hp : p.Prime) (hnot : ¬ (p ∣ m))
    (hmin : IsMinVanishing (m * p) b B)
    {x₀ : α} (hx₀ : x₀ ∈ B) (hb_x₀ : b x₀ = 0)
    (hb_lt : ∀ x ∈ B, b x < m * p) :
    (∀ u < p, ∀ w < p,
      crtSlicePoly B b m p u %ₘ cyclotomic m ℚ = crtSlicePoly B b m p w %ₘ cyclotomic m ℚ) ∧
    ((∃ x₁ ∈ B, ¬ (p ∣ b x₁)) →
      (∀ u < p, crtSlicePoly B b m p u %ₘ cyclotomic m ℚ ≠ 0) ∧
      (∀ u < p, (crtSlice B b m p u).Nonempty) ∧
      p ≤ B.card ∧
      (B.card = p → ∀ x ∈ B, m ∣ b x)) := by
  have hmp_pos : 0 < m * p := Nat.mul_pos hm hp.pos
  obtain ⟨hdisj, hunion, hslice_mod, htotal_mod⟩ := crtSlice_properties hm hp hnot hb_lt
  have hPhi_Xmp : cyclotomic (m * p) ℚ ∣ ((X : ℚ[X]) ^ (m * p) - 1) := by
    rw [← prod_cyclotomic_eq_X_pow_sub_one hmp_pos ℚ]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_refl _, hmp_pos.ne'⟩)
  have hdvd_poly_sum : cyclotomic (m * p) ℚ ∣
      ∑ u ∈ Finset.range p, (X : ℚ[X]) ^ (u * m) * (expand ℚ p) (crtSlicePoly B b m p u) := by
    simpa using dvd_add (dvd_trans hPhi_Xmp htotal_mod) hmin.1.2
  have hcongr := cyclotomic_coprime_prime_slices_congr hm hp hnot (crtSlicePoly B b m p) hdvd_poly_sum
  refine ⟨hcongr, ?_⟩
  rintro ⟨x₁, hx₁, hnot_dvd_x₁⟩
  -- Show the common remainder cannot be zero!
  have hrem_ne0 : ∀ u < p, crtSlicePoly B b m p u %ₘ cyclotomic m ℚ ≠ 0 := by
    intro u hu hzero
    -- Then `crtSlicePoly B b m p w %ₘ cyclotomic m ℚ = 0` for all `w < p`
    obtain ⟨u₁, hu₁, v₁, -, huv₁⟩ := crt_pair_surj hm hp hnot (hb_lt x₁ hx₁)
    have hu₁_ne0 : u₁ ≠ 0 := by
      intro h0
      subst h0
      have hmod_p : b x₁ % p = 0 := by
        rw [← huv₁, zero_mul, zero_add, Nat.mod_mod_of_dvd _ (dvd_mul_left p m), Nat.mul_mod_left]
      exact hnot_dvd_x₁ (Nat.dvd_of_mod_eq_zero hmod_p)
    have hzero₁ : crtSlicePoly B b m p u₁ %ₘ cyclotomic m ℚ = 0 := by
      rw [hcongr u₁ hu₁ u hu, hzero]
    have hPhi_m_Qu₁ : cyclotomic m ℚ ∣ crtSlicePoly B b m p u₁ :=
      (modByMonic_eq_zero_iff_dvd (cyclotomic.monic m ℚ)).mp hzero₁
    have hPhi_mp_exp : cyclotomic (m * p) ℚ ∣ (expand ℚ p) (cyclotomic m ℚ) := by
      rw [cyclotomic_expand_eq_cyclotomic_mul hp hnot ℚ]
      exact dvd_mul_right _ _
    have hPhi_mp_Qu₁ : cyclotomic (m * p) ℚ ∣
        (X : ℚ[X]) ^ (u₁ * m) * (expand ℚ p) (crtSlicePoly B b m p u₁) := by
      rcases hPhi_m_Qu₁ with ⟨K, hK⟩
      exact dvd_mul_of_dvd_right
        (dvd_trans hPhi_mp_exp ⟨(expand ℚ p) K, by rw [hK, map_mul]⟩) _
    have hPhi_mp_slice₁ : cyclotomic (m * p) ℚ ∣
        ∑ x ∈ crtSlice B b m p u₁, (X : ℚ[X]) ^ (b x) := by
      simpa using dvd_sub hPhi_mp_Qu₁ (dvd_trans hPhi_Xmp (hslice_mod u₁ hu₁))
    have hx₁_mem : x₁ ∈ crtSlice B b m p u₁ := by
      refine Finset.mem_filter.mpr ⟨hx₁, ?_⟩
      rw [← huv₁, Nat.mod_mod_of_dvd _ (dvd_mul_left p m), Nat.add_mul_mod_self_right]
    have hssub : crtSlice B b m p u₁ ⊂ B := by
      dsimp [crtSlice]
      rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ B)]
      refine ⟨x₀, hx₀, ?_⟩
      simp only [Finset.mem_filter, hb_x₀, Nat.zero_mod]
      rintro ⟨-, h0⟩
      have h0' : (0 * m) % p = (u₁ * m) % p := by simpa using h0
      exact hu₁_ne0 (mul_mod_prime_inj hp hnot hp.pos hu₁ h0').symm
    exact hmin.2 (crtSlice B b m p u₁) hssub ⟨⟨x₁, hx₁_mem⟩, hPhi_mp_slice₁⟩
  -- Every slice `u < p` is nonempty
  have hslice_ne : ∀ u < p, (crtSlice B b m p u).Nonempty := by
    intro u hu
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hpoly0 : crtSlicePoly B b m p u = 0 := by
      dsimp [crtSlicePoly]
      refine Finset.sum_eq_zero (fun v _ => ?_)
      have hcell0 : B.filter (fun x => b x = (u * m + v * p) % (m * p)) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxB, hbx⟩
        have hx_slice : x ∈ crtSlice B b m p u := by
          refine Finset.mem_filter.mpr ⟨hxB, ?_⟩
          rw [hbx, Nat.mod_mod_of_dvd _ (dvd_mul_left p m), Nat.add_mul_mod_self_right]
        rw [hempty] at hx_slice
        exact Finset.notMem_empty x hx_slice
      rw [hcell0]
      simp
    refine hrem_ne0 u hu ?_
    rw [hpoly0, zero_modByMonic]
  -- `p ≤ B.card`
  have hsum_card : ∑ u ∈ Finset.range p, (crtSlice B b m p u).card = B.card := by
    rw [← Finset.card_biUnion hdisj, hunion]
  have hp_le_card : p ≤ B.card := by
    calc p = ∑ _u ∈ Finset.range p, 1 := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      _ ≤ ∑ u ∈ Finset.range p, (crtSlice B b m p u).card :=
          Finset.sum_le_sum (fun u hu => (hslice_ne u (Finset.mem_range.mp hu)).card_pos)
      _ = B.card := hsum_card
  refine ⟨hrem_ne0, hslice_ne, hp_le_card, ?_⟩
  intro hcard_eq
  -- Every slice `u < p` has cardinality 1!
  have hcard1 : ∀ u < p, (crtSlice B b m p u).card = 1 := by
    intro u₀ hu₀
    have hge1 : 1 ≤ (crtSlice B b m p u₀).card := (hslice_ne u₀ hu₀).card_pos
    by_contra hne1
    have hgt1 : 1 < (crtSlice B b m p u₀).card := by omega
    have hlt_sum : ∑ _u ∈ Finset.range p, 1 <
        ∑ u ∈ Finset.range p, (crtSlice B b m p u).card := by
      refine Finset.sum_lt_sum (fun u hu => (hslice_ne u (Finset.mem_range.mp hu)).card_pos) ?_
      exact ⟨u₀, Finset.mem_range.mpr hu₀, hgt1⟩
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one, hsum_card, hcard_eq] at hlt_sum
    omega
  -- Identify `crtSlicePoly B b m p u = X ^ v_u` for each `u < p`
  have hpoly_singleton : ∀ u < p, ∃ x_u ∈ B, ∃ v_u < m,
      crtSlice B b m p u = {x_u} ∧
      b x_u = (u * m + v_u * p) % (m * p) ∧
      crtSlicePoly B b m p u = (X : ℚ[X]) ^ v_u := by
    intro u hu
    rcases Finset.card_eq_one.mp (hcard1 u hu) with ⟨x_u, hslice_eq⟩
    have hx_u_mem : x_u ∈ crtSlice B b m p u := by
      rw [hslice_eq]; exact Finset.mem_singleton_self x_u
    have hx_u_B : x_u ∈ B := (Finset.mem_filter.mp hx_u_mem).1
    have hx_u_mod : b x_u % p = (u * m) % p := (Finset.mem_filter.mp hx_u_mem).2
    obtain ⟨u', hu', v_u, hv_u, huv_u⟩ := crt_pair_surj hm hp hnot (hb_lt x_u hx_u_B)
    have hu'_eq : u' = u := by
      apply mul_mod_prime_inj hp hnot hu' hu
      have h1 := congrArg (· % p) huv_u
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_left p m), Nat.add_mul_mod_self_right] at h1
      exact h1.trans hx_u_mod
    rw [hu'_eq] at huv_u
    refine ⟨x_u, hx_u_B, v_u, hv_u, hslice_eq, huv_u.symm, ?_⟩
    dsimp [crtSlicePoly]
    rw [Finset.sum_eq_single v_u]
    · have hcell_eq : B.filter (fun x => b x = (u * m + v_u * p) % (m * p)) = {x_u} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hxB, hbx⟩
          have hx_s : x ∈ crtSlice B b m p u := by
            refine Finset.mem_filter.mpr ⟨hxB, ?_⟩
            rw [hbx, Nat.mod_mod_of_dvd _ (dvd_mul_left p m), Nat.add_mul_mod_self_right]
          rw [hslice_eq, Finset.mem_singleton] at hx_s
          exact hx_s
        · rintro rfl; exact ⟨hx_u_B, huv_u.symm⟩
      rw [hcell_eq]
      simp
    · intro v hv hne
      have hv_lt : v < m := Finset.mem_range.mp hv
      have hcell0 : B.filter (fun x => b x = (u * m + v * p) % (m * p)) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxB, hbx⟩
        have hx_s : x ∈ crtSlice B b m p u := by
          refine Finset.mem_filter.mpr ⟨hxB, ?_⟩
          rw [hbx, Nat.mod_mod_of_dvd _ (dvd_mul_left p m), Nat.add_mul_mod_self_right]
        rw [hslice_eq, Finset.mem_singleton] at hx_s
        subst hx_s
        have heq_mod : (u * m + v * p) % (m * p) = (u * m + v_u * p) % (m * p) :=
          hbx.symm.trans huv_u.symm
        exact hne (crt_pair_inj hm hp hnot hu hv_lt hu hv_u heq_mod).2
      rw [hcell0]
      simp
    · intro habs; exact False.elim (habs (Finset.mem_range.mpr hv_u))
  -- Slice `0` has `crtSlicePoly B b m p 0 = 1`
  obtain ⟨x_z, -, v_z, hv_z, hslice0_eq, hbz_eq, hpoly0_eq⟩ := hpoly_singleton 0 hp.pos
  have hx₀_in0 : x₀ ∈ crtSlice B b m p 0 := by
    simp [crtSlice, hx₀, hb_x₀]
  rw [hslice0_eq, Finset.mem_singleton] at hx₀_in0
  subst hx₀_in0
  have hv_z0 : v_z = 0 := by
    have heq0 : (0 * m + v_z * p) % (m * p) = (0 * m + 0 * p) % (m * p) := by
      rw [← hbz_eq, hb_x₀]; simp
    exact (crt_pair_inj hm hp hnot hp.pos hv_z hp.pos hm heq0).2
  rw [hv_z0, pow_zero] at hpoly0_eq
  -- Now for any `x ∈ B`, find its slice `u < p` and deduce `v_u = 0`, hence `m ∣ b x`!
  intro x hx
  have hx_bi : x ∈ (Finset.range p).biUnion (crtSlice B b m p) := by rwa [hunion]
  rcases Finset.mem_biUnion.mp hx_bi with ⟨u, hu_mem, hx_u⟩
  have hu_lt : u < p := Finset.mem_range.mp hu_mem
  obtain ⟨y_u, -, v_u, hv_u, hslice_u_eq, hby_u, hpoly_u⟩ := hpoly_singleton u hu_lt
  rw [hslice_u_eq, Finset.mem_singleton] at hx_u
  subst hx_u
  have hv_u0 : v_u = 0 := by
    by_contra hne0
    have hv_pos : 0 < v_u := by omega
    have hrem_eq := hcongr u hu_lt 0 hp.pos
    rw [hpoly_u, hpoly0_eq] at hrem_eq
    have hdvd_diff : cyclotomic m ℚ ∣ ((X : ℚ[X]) ^ v_u - 1) := by
      have h1 := (modByMonic_cyclotomic_deg_and_dvd hm ((X : ℚ[X]) ^ v_u)).2
      have h2 := (modByMonic_cyclotomic_deg_and_dvd hm (1 : ℚ[X])).2
      rw [← hrem_eq] at h2
      simpa using dvd_sub h1 h2
    exact not_cyclotomic_dvd_X_pow_sub_one_of_lt hv_pos hv_u hdvd_diff
  rw [hv_u0, zero_mul, add_zero] at hby_u
  rw [hby_u]
  exact (Nat.dvd_mod_iff (dvd_mul_right m p)).mpr (dvd_mul_left m u)

/-- **Reduction of Any Primitive Minimal Block of Weight `≤ 7`**:
Either `d = 7` (with `B.card = 7` and `B.image b = Finset.range 7`, type `R_7`), or `d ∣ 30`. -/
theorem primitive_block_7_or_dvd_30 {α : Type*} {d : ℕ} (hd : 1 < d)
    {b : α → ℕ} {B : Finset α} (hcard : B.card ≤ 7) (hmin : IsMinVanishing d b B)
    {x₀ : α} (hx₀ : x₀ ∈ B) (hb_x₀ : b x₀ = 0) (hb_lt : ∀ x ∈ B, b x < d)
    (hprim : ∀ p : ℕ, p.Prime → p ∣ d → ∃ x ∈ B, ¬ (p ∣ b x)) :
    (d = 7 ∧ B.card = 7 ∧ B.image b = Finset.range 7) ∨ d ∣ 30 := by
  have hsqfree := cyclotomic_squarefree_reduction hd hmin hx₀ hb_x₀ hprim
  -- Every prime factor `p ∣ d` satisfies `p ≤ B.card ≤ 7`
  have hprime_le : ∀ p : ℕ, p.Prime → p ∣ d → p ≤ B.card := by
    intro p hp hp_d
    let m := d / p
    have hmp : m * p = d := Nat.div_mul_cancel hp_d
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · rw [h0, zero_mul] at hmp; omega
      · exact hpos
    have hnot_p_m : ¬ (p ∣ m) := by
      intro hpm
      rcases hpm with ⟨k, hk⟩
      apply hsqfree p hp
      refine ⟨k, ?_⟩
      rw [← hmp, hk]; ring
    have hmin_mp : IsMinVanishing (m * p) b B := by rwa [hmp]
    have hb_lt_mp : ∀ x ∈ B, b x < m * p := by rwa [hmp]
    exact ((minVanishing_coprime_prime_slices hm_pos hp hnot_p_m hmin_mp hx₀ hb_x₀ hb_lt_mp).2
      (hprim p hp hp_d)).2.2.1
  by_cases h7 : 7 ∣ d
  · left
    have hp7 : Nat.Prime 7 := by decide
    have h7_le : 7 ≤ B.card := hprime_le 7 hp7 h7
    have hB_card7 : B.card = 7 := by omega
    let m := d / 7
    have hmp : m * 7 = d := Nat.div_mul_cancel h7
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · rw [h0, zero_mul] at hmp; omega
      · exact hpos
    have hnot_7_m : ¬ (7 ∣ m) := by
      rintro ⟨k, hk⟩
      exact hsqfree 7 hp7 ⟨k, by rw [← hmp, hk]; ring⟩
    have hmin_mp : IsMinVanishing (m * 7) b B := by rwa [hmp]
    have hb_lt_mp : ∀ x ∈ B, b x < m * 7 := by rwa [hmp]
    have hm_dvd_all : ∀ x ∈ B, m ∣ b x :=
      ((minVanishing_coprime_prime_slices hm_pos hp7 hnot_7_m hmin_mp hx₀ hb_x₀ hb_lt_mp).2
        (hprim 7 hp7 h7)).2.2.2 hB_card7
    have hm_eq1 : m = 1 := by
      by_contra hne1
      have hq : m.minFac.Prime := Nat.minFac_prime hne1
      have hq_m : m.minFac ∣ m := Nat.minFac_dvd m
      have hq_d : m.minFac ∣ d := dvd_trans hq_m ⟨7, hmp.symm⟩
      obtain ⟨x, hx, hnot_q⟩ := hprim m.minFac hq hq_d
      exact hnot_q (dvd_trans hq_m (hm_dvd_all x hx))
    have hd7 : d = 7 := by rw [← hmp, hm_eq1, one_mul]
    refine ⟨hd7, hB_card7, ?_⟩
    -- Since `d = 7` (`m = 1`), all 7 CRT slices `crtSlice B b 1 7 u` (`u < 7`) are nonempty!
    have hmin_17 : IsMinVanishing (1 * 7) b B := by simpa [hd7] using hmin
    have hb_lt_17 : ∀ x ∈ B, b x < 1 * 7 := by simpa [hd7] using hb_lt
    have hslice_ne : ∀ u < 7, (crtSlice B b 1 7 u).Nonempty :=
      ((minVanishing_coprime_prime_slices Nat.one_pos hp7 (by decide) hmin_17 hx₀ hb_x₀ hb_lt_17).2
        (hprim 7 hp7 h7)).2.1
    have hsub : B.image b ⊆ Finset.range 7 := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
      exact Finset.mem_range.mpr (hd7 ▸ hb_lt x hx)
    have hrng_sub : Finset.range 7 ⊆ B.image b := by
      intro u hu
      have hu_lt : u < 7 := Finset.mem_range.mp hu
      rcases hslice_ne u hu_lt with ⟨x, hx_s⟩
      rcases Finset.mem_filter.mp hx_s with ⟨hxB, hmod⟩
      have hbx_lt : b x < 7 := hd7 ▸ hb_lt x hxB
      rw [mul_one, Nat.mod_eq_of_lt hbx_lt, Nat.mod_eq_of_lt hu_lt] at hmod
      exact Finset.mem_image.mpr ⟨x, hxB, hmod⟩
    exact Finset.Subset.antisymm hsub hrng_sub
  · right
    have hd0 : d ≠ 0 := by omega
    rw [← Nat.factorization_le_iff_dvd hd0 (by decide : 30 ≠ 0)]
    intro p
    by_cases hp : p.Prime
    · by_cases hp_d : p ∣ d
      · have hval_le1 : d.factorization p ≤ 1 := by
          by_contra hgt1
          have h2 : 2 ≤ d.factorization p := by omega
          have hp2_d : p ^ 2 ∣ d :=
            dvd_trans (Nat.pow_dvd_pow p h2) (Nat.ordProj_dvd d p)
          rw [sq] at hp2_d
          exact hsqfree p hp hp2_d
        have hp_le7 : p ≤ 7 := (hprime_le p hp hp_d).trans hcard
        have hp_ne7 : p ≠ 7 := fun h => h7 (h ▸ hp_d)
        have hp_ne0 : p ≠ 0 := hp.ne_zero
        have hp_ne1 : p ≠ 1 := hp.ne_one
        have hp_ne4 : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hp)
        have hp_ne6 : p ≠ 6 := fun h => (by decide : ¬ Nat.Prime 6) (h ▸ hp)
        have hp_cases : p = 2 ∨ p = 3 ∨ p = 5 := by omega
        rcases hp_cases with rfl | rfl | rfl
        · have h1 : 1 ≤ (30 : ℕ).factorization 2 :=
            (hp.pow_dvd_iff_le_factorization (by decide : 30 ≠ 0)).mp (by decide : 2 ^ 1 ∣ 30)
          omega
        · have h1 : 1 ≤ (30 : ℕ).factorization 3 :=
            (hp.pow_dvd_iff_le_factorization (by decide : 30 ≠ 0)).mp (by decide : 3 ^ 1 ∣ 30)
          omega
        · have h1 : 1 ≤ (30 : ℕ).factorization 5 :=
            (hp.pow_dvd_iff_le_factorization (by decide : 30 ≠ 0)).mp (by decide : 5 ^ 1 ∣ 30)
          omega
      · rw [Nat.factorization_eq_zero_of_not_dvd hp_d]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime d hp]
      exact Nat.zero_le _

end TruthMines.Results.WeakTilingSmallIntegerSets
