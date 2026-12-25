module

public import TruthMines.Results.WeakTilingSmallIntegerSets.CyclotomicTower

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.WeakTilingSmallIntegerSets

open scoped BigOperators Classical
open Polynomial

/-! ## 13. Algebraic Classification Inside `μ_{30}`, Lemmas 4.1 & 4.2 -/

def templateR53 : Finset ℕ := {5, 6, 12, 18, 24, 25}
def templateZ1  : Finset ℕ := {0, 1, 2, 12, 13, 19, 20}
def templateZ2  : Finset ℕ := {0, 1, 7, 11, 17, 18, 24}

/-- `B` is a minimal block of regular `p`-gon type `R_p` at scale `s`. -/
def IsRpBlock {α : Type*} (p s : ℕ) (e : α → ℕ) (B : Finset α) : Prop :=
  p.Prime ∧ p ∣ s ∧ B.card = p ∧
  ∃ r < s, B.image (fun x => (e x % s + s - r) % s) = (Finset.range p).image (fun j => (s / p) * j)

/-- `B` is a minimal block of `μ_{30}` template type `T` (`R_{5:3}`, `Z_1`, or `Z_2`) at scale `s`. -/
def IsTemplate30Block {α : Type*} (T : Finset ℕ) (s : ℕ) (e : α → ℕ) (B : Finset α) : Prop :=
  30 ∣ s ∧ B.card = T.card ∧
  ∃ r < s, B.image (fun x => (e x % s + s - r) % s) = T.image (fun t => (s / 30) * t)

/-- Integer distance between canonical `[0, N)` representatives of `a, b : ZMod N`. -/
def zmodDist {N : ℕ} (a b : ZMod N) : ℕ :=
  Int.natAbs ((a.val : ℤ) - (b.val : ℤ))

/-- Explicit formula `Φ_6(X) = X^2 - X + 1` in `ℚ[X]`. -/
lemma cyclotomic_6_rat : cyclotomic 6 ℚ = (X : ℚ[X]) ^ 2 - X + 1 := by
  have hprod := prod_cyclotomic_eq_X_pow_sub_one (by decide : 0 < 6) ℚ
  have hdiv6 : (6 : ℕ).divisors = {1, 2, 3, 6} := by decide
  rw [hdiv6] at hprod
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
     Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton] at hprod
  have h1 : cyclotomic 1 ℚ = X - 1 := cyclotomic_one ℚ
  have h2 : cyclotomic 2 ℚ = X + 1 := cyclotomic_two ℚ
  have h3 : cyclotomic 3 ℚ = 1 + X + X ^ 2 := by
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    rw [cyclotomic_prime ℚ 3]
    simp [Finset.sum_range_succ]
  rw [h1, h2, h3] at hprod
  let Q : ℚ[X] := (X - 1) * ((X + 1) * (1 + X + X ^ 2))
  have hQ_ne0 : Q ≠ 0 := by
    intro h0
    have hev := congrArg (eval (2 : ℚ)) h0
    norm_num [Q] at hev
  have hlhs : Q * cyclotomic 6 ℚ = Q * ((X : ℚ[X]) ^ 2 - X + 1) := by
    have hmul_c : (X - 1) * ((X + 1) * ((1 + X + X ^ 2) * cyclotomic 6 ℚ)) = Q * cyclotomic 6 ℚ := by
      dsimp [Q]; ring
    rw [← hmul_c, hprod]
    dsimp [Q]; ring
  exact mul_left_cancel₀ hQ_ne0 hlhs

/-- Coordinates `(a, b) ∈ ℤ × ℤ` such that `X^v ≡ a + b X (mod Φ_6(X))` for `v < 6`. -/
def phi6Vec : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (-1, 1)
  | 3 => (-1, 0)
  | 4 => (0, -1)
  | _ => (1, -1)

lemma cyclotomic_6_dvd_sub_phi6Vec {v : ℕ} (hv : v < 6) :
    cyclotomic 6 ℚ ∣
      ((X : ℚ[X]) ^ v - (C ((phi6Vec v).1 : ℚ) + C ((phi6Vec v).2 : ℚ) * X)) := by
  rw [cyclotomic_6_rat]
  have hcases : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by simp [phi6Vec]⟩
  · exact ⟨0, by simp [phi6Vec]⟩
  · exact ⟨1, by simp [phi6Vec]; ring⟩
  · exact ⟨X + 1, by simp [phi6Vec]; ring⟩
  · exact ⟨X ^ 2 + X, by simp [phi6Vec]; ring⟩
  · exact ⟨X ^ 3 + X ^ 2 - 1, by simp [phi6Vec]; ring⟩

lemma cyclotomic_6_dvd_linear_iff (a b : ℤ) :
    cyclotomic 6 ℚ ∣ (C (a : ℚ) + C (b : ℚ) * (X : ℚ[X])) ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro hdvd
    set L : ℚ[X] := C (a : ℚ) + C (b : ℚ) * (X : ℚ[X]) with hL_def
    have hL0 : L = 0 := by
      by_contra hne
      have hle := natDegree_le_of_dvd hdvd hne
      rw [natDegree_cyclotomic] at hle
      have htot : (6 : ℕ).totient = 2 := by decide
      have hdegL : L.natDegree ≤ 1 := by
        rw [hL_def]
        refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
        · rw [natDegree_C]; omega
        · simpa using natDegree_C_mul_X_pow_le (b : ℚ) 1
      omega
    have hc0 := congrArg (fun P : ℚ[X] => P.coeff 0) hL0
    have hc1 := congrArg (fun P : ℚ[X] => P.coeff 1) hL0
    simp only [hL_def, coeff_add, coeff_C_zero, coeff_C_mul, coeff_X_zero, mul_zero, add_zero,
      coeff_zero, coeff_C_of_ne_zero one_ne_zero, coeff_X_one, mul_one, zero_add] at hc0 hc1
    exact ⟨Int.cast_injective (α := ℚ) hc0, Int.cast_injective (α := ℚ) hc1⟩
  · rintro ⟨rfl, rfl⟩
    simp

lemma phi6_singleton_check :
    ∀ v₀ v₁ : Fin 6, phi6Vec v₁.val = phi6Vec v₀.val ↔ v₁ = v₀ := by
  decide

lemma phi6_pair_check :
    ∀ v₀ v₁ v₂ : Fin 6,
      ((phi6Vec v₁.val).1 + (phi6Vec v₂.val).1 = (phi6Vec v₀.val).1 ∧
       (phi6Vec v₁.val).2 + (phi6Vec v₂.val).2 = (phi6Vec v₀.val).2) ↔
      ((v₁.val = (v₀.val + 1) % 6 ∧ v₂.val = (v₀.val + 5) % 6) ∨
       (v₁.val = (v₀.val + 5) % 6 ∧ v₂.val = (v₀.val + 1) % 6)) := by
  decide

lemma phi6_triple_check :
    ∀ v₀ v₁ v₂ v₃ : Fin 6,
      (phi6Vec v₁.val).1 + (phi6Vec v₂.val).1 + (phi6Vec v₃.val).1 = (phi6Vec v₀.val).1 →
      (phi6Vec v₁.val).2 + (phi6Vec v₂.val).2 + (phi6Vec v₃.val).2 = (phi6Vec v₀.val).2 →
      (v₁.val + 3) % 6 = v₂.val ∨ (v₁.val + 3) % 6 = v₃.val ∨ (v₂.val + 3) % 6 = v₃.val := by
  decide
/-- `Φ_{30}(X)` divides `1 + X^{15}` in `ℚ[X]`. -/
lemma cyclotomic_30_dvd_one_add_X_pow_15 :
    cyclotomic 30 ℚ ∣ (1 + (X : ℚ[X]) ^ 15) := by
  have hPhi_X30 : cyclotomic 30 ℚ ∣ ((X : ℚ[X]) ^ 30 - 1) := by
    rw [← prod_cyclotomic_eq_X_pow_sub_one (by decide : 0 < 30) ℚ]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_refl 30, by decide⟩)
  have hfac : ((X : ℚ[X]) ^ 30 - 1) = ((X : ℚ[X]) ^ 15 - 1) * (1 + (X : ℚ[X]) ^ 15) := by ring
  rw [hfac] at hPhi_X30
  have hirr : Irreducible (cyclotomic 30 ℚ) := cyclotomic.irreducible_rat (by decide : 0 < 30)
  have hnot : ¬ (cyclotomic 30 ℚ ∣ ((X : ℚ[X]) ^ 15 - 1)) :=
    not_cyclotomic_dvd_X_pow_sub_one_of_lt (by decide : 0 < 15) (by decide : 15 < 30)
  exact ((Irreducible.coprime_iff_not_dvd hirr).mpr hnot).dvd_of_dvd_mul_left hPhi_X30

/-- `Φ_{30}(X)` divides `1 + X^{10} + X^{20}` in `ℚ[X]`. -/
lemma cyclotomic_30_dvd_one_add_X10_add_X20 :
    cyclotomic 30 ℚ ∣ (1 + (X : ℚ[X]) ^ 10 + (X : ℚ[X]) ^ 20) := by
  have hPhi_X30 : cyclotomic 30 ℚ ∣ ((X : ℚ[X]) ^ 30 - 1) := by
    rw [← prod_cyclotomic_eq_X_pow_sub_one (by decide : 0 < 30) ℚ]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_refl 30, by decide⟩)
  have hfac : ((X : ℚ[X]) ^ 30 - 1) =
      ((X : ℚ[X]) ^ 10 - 1) * (1 + (X : ℚ[X]) ^ 10 + (X : ℚ[X]) ^ 20) := by ring
  rw [hfac] at hPhi_X30
  have hirr : Irreducible (cyclotomic 30 ℚ) := cyclotomic.irreducible_rat (by decide : 0 < 30)
  have hnot : ¬ (cyclotomic 30 ℚ ∣ ((X : ℚ[X]) ^ 10 - 1)) :=
    not_cyclotomic_dvd_X_pow_sub_one_of_lt (by decide : 0 < 10) (by decide : 10 < 30)
  exact ((Irreducible.coprime_iff_not_dvd hirr).mpr hnot).dvd_of_dvd_mul_left hPhi_X30

/-- If `x₁, x₂ ∈ B` satisfy `(c x₁ + 15) % 30 = c x₂` with `c x₂ < 30`, then `{x₁, x₂}` is
`Φ_{30}`-vanishing (and `x₁ ≠ x₂`), so `B = {x₁, x₂}` if `IsMinVanishing 30 c B`. -/
lemma mu30_opposite_pair_eq {α : Type*} {B : Finset α} {c : α → ℕ}
    (hmin : IsMinVanishing 30 c B) (hc_lt : ∀ x ∈ B, c x < 30)
    {x₁ x₂ : α} (hx₁ : x₁ ∈ B) (hx₂ : x₂ ∈ B) (hopp : (c x₁ + 15) % 30 = c x₂) :
    B = {x₁, x₂} ∧ x₁ ≠ x₂ := by
  have hne : x₁ ≠ x₂ := by
    intro h; subst h
    have := hc_lt x₁ hx₁; omega
  have hvan : IsVanishingSub 30 c ({x₁, x₂} : Finset α) := by
    refine ⟨⟨x₁, Finset.mem_insert_self _ _⟩, ?_⟩
    rw [Finset.sum_pair hne, ← hopp]
    have hPhi_X30 : cyclotomic 30 ℚ ∣ ((X : ℚ[X]) ^ 30 - 1) := by
      rw [← prod_cyclotomic_eq_X_pow_sub_one (by decide : 0 < 30) ℚ]
      exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_refl 30, by decide⟩)
    have hmod := dvd_trans hPhi_X30 (X_pow_sub_X_pow_mod_dvd_rat (m := 30) (c x₁ + 15))
    have h15 : cyclotomic 30 ℚ ∣ ((X : ℚ[X]) ^ (c x₁) + (X : ℚ[X]) ^ (c x₁ + 15)) := by
      have h1 : (X : ℚ[X]) ^ (c x₁) + (X : ℚ[X]) ^ (c x₁ + 15) =
          (X : ℚ[X]) ^ (c x₁) * (1 + (X : ℚ[X]) ^ 15) := by rw [pow_add]; ring
      rw [h1]
      exact dvd_mul_of_dvd_right cyclotomic_30_dvd_one_add_X_pow_15 _
    simpa [add_sub_assoc] using dvd_sub h15 hmod
  have hsub : ({x₁, x₂} : Finset α) ⊆ B := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hx₁
    · rw [Finset.mem_singleton.mp hx']; exact hx₂
  by_contra hnot_eq
  have hneq : ({x₁, x₂} : Finset α) ≠ B := fun h => hnot_eq ⟨h.symm, hne⟩
  exact hmin.2 {x₁, x₂} (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hneq⟩) hvan

/-- Explicit 6-element `R_{5:3}` configuration in `Fin 30` with doubled slice `u₂` and base `v₀`. -/
def r53Config (u₂ : Fin 5) (v₀ : Fin 6) : Finset ℕ :=
  ((Finset.range 5).erase u₂.val).image (fun u => (u * 6 + v₀.val * 5) % 30) ∪
  {(u₂.val * 6 + ((v₀.val + 1) % 6) * 5) % 30, (u₂.val * 6 + ((v₀.val + 5) % 6) * 5) % 30}

/-- Explicit 7-element `Z_1`/`Z_2` configuration in `Fin 30` with doubled slices `u_a, u_b`. -/
def zConfig (ua ub : Fin 5) (v₀ : Fin 6) : Finset ℕ :=
  (((Finset.range 5).erase ua.val).erase ub.val).image (fun u => (u * 6 + v₀.val * 5) % 30) ∪
  {(ua.val * 6 + ((v₀.val + 1) % 6) * 5) % 30, (ua.val * 6 + ((v₀.val + 5) % 6) * 5) % 30,
   (ub.val * 6 + ((v₀.val + 1) % 6) * 5) % 30, (ub.val * 6 + ((v₀.val + 5) % 6) * 5) % 30}

lemma r53Config_shift_check :
    ∀ (u₂ : Fin 5) (v₀ : Fin 6),
      ∃ r ∈ Finset.range 30,
        (r53Config u₂ v₀).image (fun c => (c + 30 - r) % 30) = templateR53 := by
  decide

lemma zConfig_shift_check :
    ∀ (ua ub : Fin 5), ua ≠ ub → ∀ (v₀ : Fin 6),
      (∃ r ∈ Finset.range 30,
        (zConfig ua ub v₀).image (fun c => (c + 30 - r) % 30) = templateZ1) ∨
      (∃ r ∈ Finset.range 30,
        (zConfig ua ub v₀).image (fun c => (c + 30 - r) % 30) = templateZ2) := by
  decide

/-- Helper: for `B` with `c x < 30`, `crtSlicePoly B c 6 5 u` (`u < 5`) equals
`∑ x ∈ crtSlice B c 6 5 u, X ^ ((5 * c x) % 6)`. -/
lemma crtSlicePoly_6_5_eq_sum {α : Type*} (B : Finset α) (c : α → ℕ)
    (hc_lt : ∀ x ∈ B, c x < 30) {u : ℕ} (_hu : u < 5) :
    crtSlicePoly B c 6 5 u =
      ∑ x ∈ crtSlice B c 6 5 u, (X : ℚ[X]) ^ ((5 * c x) % 6) := by
  have hmaps : ∀ x ∈ crtSlice B c 6 5 u, (5 * c x) % 6 ∈ Finset.range 6 :=
    fun x _ => Finset.mem_range.mpr (Nat.mod_lt _ (by decide))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  dsimp [crtSlicePoly]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  have hv_lt : v < 6 := Finset.mem_range.mp hv
  have hfilt_eq : (crtSlice B c 6 5 u).filter (fun x => (5 * c x) % 6 = v) =
      B.filter (fun x => c x = (u * 6 + v * 5) % 30) := by
    ext x
    simp only [crtSlice, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hxB, hmod5⟩, hmod6⟩
      have hlt := hc_lt x hxB
      exact ⟨hxB, by omega⟩
    · rintro ⟨hxB, hcx⟩
      exact ⟨⟨hxB, by omega⟩, by omega⟩
  have hsum_const : ∑ x ∈ (crtSlice B c 6 5 u).filter (fun x => (5 * c x) % 6 = v),
      (X : ℚ[X]) ^ ((5 * c x) % 6) =
      ∑ _x ∈ B.filter (fun x => c x = (u * 6 + v * 5) % 30), (X : ℚ[X]) ^ v := by
    rw [← hfilt_eq]
    exact Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2])
  rw [hsum_const, Finset.sum_const, nsmul_eq_mul, map_natCast]

lemma finset_pair_pair_union_eq (a₁ a₂ b₁ b₂ : ℕ) (S : Finset ℕ) :
    ({a₁, a₂} : Finset ℕ) ∪ ({b₁, b₂} ∪ S) = S ∪ {a₁, a₂, b₁, b₂} := by
  ext z
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- **Classification of Minimal `Φ_{30}`-Vanishing Blocks of Weight `≤ 7`**:
Any `IsMinVanishing 30 c B` (`B.card ≤ 7`, `x₀ ∈ B`, `c x₀ = 0`, `∀ x ∈ B, c x < 30`) is one of
`R_2`, `R_3`, `R_5` (unshifted from `0`) or a mod-30 shift of `templateR53`, `templateZ1`, `templateZ2`. -/
lemma classify_mu30_block {α : Type*} {B : Finset α} {c : α → ℕ}
    (hcard : B.card ≤ 7) (hmin : IsMinVanishing 30 c B)
    {x₀ : α} (hx₀ : x₀ ∈ B) (hc_x₀ : c x₀ = 0) (hc_lt : ∀ x ∈ B, c x < 30) :
    (B.card = 2 ∧ B.image c = {0, 15}) ∨
    (B.card = 3 ∧ B.image c = {0, 10, 20}) ∨
    (B.card = 5 ∧ B.image c = {0, 6, 12, 18, 24}) ∨
    (B.card = 6 ∧ ∃ r < 30, B.image (fun x => (c x + 30 - r) % 30) = templateR53) ∨
    (B.card = 7 ∧ ∃ r < 30, B.image (fun x => (c x + 30 - r) % 30) = templateZ1) ∨
    (B.card = 7 ∧ ∃ r < 30, B.image (fun x => (c x + 30 - r) % 30) = templateZ2) := by
  by_cases hex5 : ∃ x₁ ∈ B, ¬ (5 ∣ c x₁)
  · -- Case 2: Not all `c x` are multiples of `5`. Apply Tower Lemma 2 at `(m = 6, p = 5)`.
    have hp5 : Nat.Prime 5 := by decide
    have hmin_65 : IsMinVanishing (6 * 5) c B := hmin
    have hc_lt_65 : ∀ x ∈ B, c x < 6 * 5 := hc_lt
    obtain ⟨hcongr, hmain⟩ :=
      minVanishing_coprime_prime_slices (by decide : 0 < 6) hp5 (by decide : ¬ 5 ∣ 6)
        hmin_65 hx₀ hc_x₀ hc_lt_65
    obtain ⟨_, hslice_ne, h5_le_card, _⟩ := hmain hex5
    obtain ⟨hdisj, hunion, _, _⟩ :=
      crtSlice_properties (B := B) (b := c) (by decide : 0 < 6) hp5 (by decide : ¬ 5 ∣ 6) hc_lt_65
    let Su (u : ℕ) : Finset α := crtSlice B c 6 5 u
    have hsum_card : ∑ u ∈ Finset.range 5, (Su u).card = B.card := by
      dsimp [Su]; rw [← Finset.card_biUnion hdisj, hunion]
    have hSu_ge1 : ∀ u < 5, 1 ≤ (Su u).card := fun u hu => (hslice_ne u hu).card_pos
    -- At least one slice `u₀ < 5` has `(Su u₀).card = 1` (else sum ≥ 10 > 7)
    have hex_card1 : ∃ u₀ < 5, (Su u₀).card = 1 := by
      by_contra hall
      push Not at hall
      have hge2 : ∀ u ∈ Finset.range 5, 2 ≤ (Su u).card := by
        intro u hu
        have hu_lt := Finset.mem_range.mp hu
        have := hSu_ge1 u hu_lt
        have := hall u hu_lt
        omega
      have h10 : 10 ≤ ∑ u ∈ Finset.range 5, (Su u).card := by
        calc 10 = ∑ _u ∈ Finset.range 5, 2 := by decide
          _ ≤ ∑ u ∈ Finset.range 5, (Su u).card := Finset.sum_le_sum hge2
      omega
    rcases hex_card1 with ⟨u₀, hu₀, hcard_u₀⟩
    rcases Finset.card_eq_one.mp hcard_u₀ with ⟨x_star, hSu₀_eq⟩
    have hx_star_B : x_star ∈ B := by
      have hm : x_star ∈ Su u₀ := by rw [hSu₀_eq]; exact Finset.mem_singleton_self _
      exact (Finset.mem_filter.mp hm).1
    let v₀ : Fin 6 := ⟨(5 * c x_star) % 6, Nat.mod_lt _ (by decide)⟩
    -- Translate `crtSlicePoly` congruence mod `Φ_6` to `phi6Vec` sum equality!
    have hvec_eq : ∀ u < 5,
        (∑ x ∈ Su u, (phi6Vec ((5 * c x) % 6)).1 = (phi6Vec v₀.val).1) ∧
        (∑ x ∈ Su u, (phi6Vec ((5 * c x) % 6)).2 = (phi6Vec v₀.val).2) := by
      intro u hu
      have hrem := hcongr u hu u₀ hu₀
      have hdvd_pq : cyclotomic 6 ℚ ∣ (crtSlicePoly B c 6 5 u - crtSlicePoly B c 6 5 u₀) := by
        have h1 := (modByMonic_cyclotomic_deg_and_dvd (by decide : 0 < 6) (crtSlicePoly B c 6 5 u)).2
        have h2 := (modByMonic_cyclotomic_deg_and_dvd (by decide : 0 < 6) (crtSlicePoly B c 6 5 u₀)).2
        rw [← hrem] at h2
        simpa using dvd_sub h1 h2
      rw [crtSlicePoly_6_5_eq_sum B c hc_lt hu, crtSlicePoly_6_5_eq_sum B c hc_lt hu₀] at hdvd_pq
      have hSu₀_sum : ∑ x ∈ crtSlice B c 6 5 u₀, (X : ℚ[X]) ^ ((5 * c x) % 6) =
          (X : ℚ[X]) ^ v₀.val := by
        change ∑ x ∈ Su u₀, _ = _
        rw [hSu₀_eq, Finset.sum_singleton]
      rw [hSu₀_sum] at hdvd_pq
      change cyclotomic 6 ℚ ∣ (∑ x ∈ Su u, (X : ℚ[X]) ^ ((5 * c x) % 6) - (X : ℚ[X]) ^ v₀.val) at hdvd_pq
      have hdvd_u : cyclotomic 6 ℚ ∣
          (∑ x ∈ Su u, (X : ℚ[X]) ^ ((5 * c x) % 6) -
            (C ((∑ x ∈ Su u, (phi6Vec ((5 * c x) % 6)).1 : ℤ) : ℚ) +
             C ((∑ x ∈ Su u, (phi6Vec ((5 * c x) % 6)).2 : ℤ) : ℚ) * X)) := by
        have hlin : C ((∑ x ∈ Su u, (phi6Vec ((5 * c x) % 6)).1 : ℤ) : ℚ) +
            C ((∑ x ∈ Su u, (phi6Vec ((5 * c x) % 6)).2 : ℤ) : ℚ) * (X : ℚ[X]) =
            ∑ x ∈ Su u, (C ((phi6Vec ((5 * c x) % 6)).1 : ℚ) +
              C ((phi6Vec ((5 * c x) % 6)).2 : ℚ) * X) := by
          push_cast
          simp [map_sum, Finset.sum_add_distrib, Finset.sum_mul]
        rw [hlin, ← Finset.sum_sub_distrib]
        exact Finset.dvd_sum (fun x _ => cyclotomic_6_dvd_sub_phi6Vec (Nat.mod_lt _ (by decide)))
      have hdvd_0 : cyclotomic 6 ℚ ∣
          ((X : ℚ[X]) ^ v₀.val -
            (C ((phi6Vec v₀.val).1 : ℚ) + C ((phi6Vec v₀.val).2 : ℚ) * X)) :=
        cyclotomic_6_dvd_sub_phi6Vec v₀.isLt
      have hdvd_lin : cyclotomic 6 ℚ ∣
          (C (((∑ x ∈ Su u, (phi6Vec ((5 * c x) % 6)).1) - (phi6Vec v₀.val).1 : ℤ) : ℚ) +
           C (((∑ x ∈ Su u, (phi6Vec ((5 * c x) % 6)).2) - (phi6Vec v₀.val).2 : ℤ) : ℚ) * X) := by
        have hcomb := dvd_add (dvd_sub hdvd_pq hdvd_u) hdvd_0
        have heq_comb :
            (∑ x ∈ Su u, (X : ℚ[X]) ^ ((5 * c x) % 6) - (X : ℚ[X]) ^ v₀.val) -
              (∑ x ∈ Su u, (X : ℚ[X]) ^ ((5 * c x) % 6) -
                (C ((∑ x ∈ Su u, (phi6Vec ((5 * c x) % 6)).1 : ℤ) : ℚ) +
                 C ((∑ x ∈ Su u, (phi6Vec ((5 * c x) % 6)).2 : ℤ) : ℚ) * X)) +
              ((X : ℚ[X]) ^ v₀.val -
                (C ((phi6Vec v₀.val).1 : ℚ) + C ((phi6Vec v₀.val).2 : ℚ) * X)) =
            C (((∑ x ∈ Su u, (phi6Vec ((5 * c x) % 6)).1) - (phi6Vec v₀.val).1 : ℤ) : ℚ) +
              C (((∑ x ∈ Su u, (phi6Vec ((5 * c x) % 6)).2) - (phi6Vec v₀.val).2 : ℤ) : ℚ) * X := by
          rw [Int.cast_sub, Int.cast_sub, map_sub, map_sub]
          ring
        rwa [heq_comb] at hcomb
      rcases (cyclotomic_6_dvd_linear_iff _ _).mp hdvd_lin with ⟨h1, h2⟩
      exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩
    -- Every slice has `(Su u).card ≤ 2` (size 3 would force an opposite pair, size ≥ 4 exceeds sum ≤ 7)!
    have hSu_le2 : ∀ u < 5, (Su u).card ≤ 2 := by
      intro u hu
      have hle3 : (Su u).card ≤ 3 := by
        have hsplit : ∑ w ∈ (Finset.range 5).erase u, (Su w).card + (Su u).card = B.card := by
          rw [Finset.sum_erase_add _ _ (Finset.mem_range.mpr hu), hsum_card]
        have hrest : 4 ≤ ∑ w ∈ (Finset.range 5).erase u, (Su w).card := by
          have hcard4 : ((Finset.range 5).erase u).card = 4 := by
            rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hu), Finset.card_range]
          calc 4 = ∑ _w ∈ (Finset.range 5).erase u, 1 := by
                rw [Finset.sum_const, hcard4, smul_eq_mul, mul_one]
            _ ≤ ∑ w ∈ (Finset.range 5).erase u, (Su w).card :=
                Finset.sum_le_sum (fun w hw => hSu_ge1 w (Finset.mem_range.mp (Finset.mem_erase.mp hw).2))
        omega
      by_contra hgt2
      have hcard3 : (Su u).card = 3 := by omega
      rcases Finset.card_eq_three.mp hcard3 with ⟨a, b, d, hab, had, hbd, hSu_eq3⟩
      have ha_Su : a ∈ Su u := by rw [hSu_eq3]; simp
      have hb_Su : b ∈ Su u := by rw [hSu_eq3]; simp
      have hd_Su : d ∈ Su u := by rw [hSu_eq3]; simp
      rcases Finset.mem_filter.mp ha_Su with ⟨haB, hamod⟩
      rcases Finset.mem_filter.mp hb_Su with ⟨hbB, hbmod⟩
      rcases Finset.mem_filter.mp hd_Su with ⟨hdB, hdmod⟩
      have ⟨hv1, hv2⟩ := hvec_eq u hu
      rw [hSu_eq3, Finset.sum_insert (by simp [hab, had]), Finset.sum_pair hbd, ← add_assoc] at hv1 hv2
      let va : Fin 6 := ⟨(5 * c a) % 6, Nat.mod_lt _ (by decide)⟩
      let vb : Fin 6 := ⟨(5 * c b) % 6, Nat.mod_lt _ (by decide)⟩
      let vd : Fin 6 := ⟨(5 * c d) % 6, Nat.mod_lt _ (by decide)⟩
      have hopp := phi6_triple_check v₀ va vb vd hv1 hv2
      have hB_gt2 : 2 < B.card := by omega
      rcases hopp with hab_opp | had_opp | hbd_opp
      · have hc_opp : (c a + 15) % 30 = c b := by
          have := hc_lt a haB; have := hc_lt b hbB
          dsimp [va, vb] at hab_opp; omega
        rcases mu30_opposite_pair_eq hmin hc_lt haB hbB hc_opp with ⟨hBeq, hne_ab⟩
        rw [hBeq, Finset.card_pair hne_ab] at hB_gt2; omega
      · have hc_opp : (c a + 15) % 30 = c d := by
          have := hc_lt a haB; have := hc_lt d hdB
          dsimp [va, vd] at had_opp; omega
        rcases mu30_opposite_pair_eq hmin hc_lt haB hdB hc_opp with ⟨hBeq, hne_ad⟩
        rw [hBeq, Finset.card_pair hne_ad] at hB_gt2; omega
      · have hc_opp : (c b + 15) % 30 = c d := by
          have := hc_lt b hbB; have := hc_lt d hdB
          dsimp [vb, vd] at hbd_opp; omega
        rcases mu30_opposite_pair_eq hmin hc_lt hbB hdB hc_opp with ⟨hBeq, hne_bd⟩
        rw [hBeq, Finset.card_pair hne_bd] at hB_gt2; omega
    -- Describe `(Su u).image c` explicitly for `(Su u).card = 1` and `(Su u).card = 2`!
    have hSu_img1 : ∀ u < 5, (Su u).card = 1 →
        (Su u).image c = {(u * 6 + v₀.val * 5) % 30} := by
      intro u hu hc1
      rcases Finset.card_eq_one.mp hc1 with ⟨a, ha_eq⟩
      have ha_Su : a ∈ Su u := by rw [ha_eq]; exact Finset.mem_singleton_self a
      rcases Finset.mem_filter.mp ha_Su with ⟨haB, hamod⟩
      have ⟨hv1, hv2⟩ := hvec_eq u hu
      rw [ha_eq, Finset.sum_singleton] at hv1 hv2
      let va : Fin 6 := ⟨(5 * c a) % 6, Nat.mod_lt _ (by decide)⟩
      have hva_eq : va = v₀ := (phi6_singleton_check v₀ va).mp (Prod.ext hv1 hv2)
      have hva_val : (5 * c a) % 6 = v₀.val := congrArg Fin.val hva_eq
      have hca_eq : c a = (u * 6 + v₀.val * 5) % 30 := by
        have := hc_lt a haB; have := v₀.isLt; omega
      rw [ha_eq, Finset.image_singleton, hca_eq]
    have hSu_img2 : ∀ u < 5, (Su u).card = 2 →
        (Su u).image c =
          {(u * 6 + ((v₀.val + 1) % 6) * 5) % 30, (u * 6 + ((v₀.val + 5) % 6) * 5) % 30} := by
      intro u hu hc2
      rcases Finset.card_eq_two.mp hc2 with ⟨a, b, hab, hab_eq⟩
      have ha_Su : a ∈ Su u := by rw [hab_eq]; simp
      have hb_Su : b ∈ Su u := by rw [hab_eq]; simp
      rcases Finset.mem_filter.mp ha_Su with ⟨haB, hamod⟩
      rcases Finset.mem_filter.mp hb_Su with ⟨hbB, hbmod⟩
      have ⟨hv1, hv2⟩ := hvec_eq u hu
      rw [hab_eq, Finset.sum_pair hab] at hv1 hv2
      let va : Fin 6 := ⟨(5 * c a) % 6, Nat.mod_lt _ (by decide)⟩
      let vb : Fin 6 := ⟨(5 * c b) % 6, Nat.mod_lt _ (by decide)⟩
      have hpair := (phi6_pair_check v₀ va vb).mp ⟨hv1, hv2⟩
      rw [hab_eq, Finset.image_insert, Finset.image_singleton]
      have hlt_a := hc_lt a haB; have hlt_b := hc_lt b hbB; have hlt_v := v₀.isLt
      rcases hpair with ⟨ha_v, hb_v⟩ | ⟨ha_v, hb_v⟩
      · dsimp [va, vb] at ha_v hb_v
        have hca : c a = (u * 6 + ((v₀.val + 1) % 6) * 5) % 30 := by omega
        have hcb : c b = (u * 6 + ((v₀.val + 5) % 6) * 5) % 30 := by omega
        rw [hca, hcb]
      · dsimp [va, vb] at ha_v hb_v
        have hca : c a = (u * 6 + ((v₀.val + 5) % 6) * 5) % 30 := by omega
        have hcb : c b = (u * 6 + ((v₀.val + 1) % 6) * 5) % 30 := by omega
        rw [hca, hcb, Finset.pair_comm]
    -- Now split on `B.card ∈ {5, 6, 7}`!
    have hB_img_bi : B.image c = (Finset.range 5).biUnion (fun u => (Su u).image c) := by
      conv_lhs => rw [← hunion]
      ext z
      simp only [Su, Finset.mem_image, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro ⟨a, ⟨u, hu, ha⟩, rfl⟩; exact ⟨u, hu, a, ha, rfl⟩
      · rintro ⟨u, hu, a, ha, rfl⟩; exact ⟨a, ⟨u, hu, ha⟩, rfl⟩
    let D2 := (Finset.range 5).filter (fun u => (Su u).card = 2)
    have hsum_split : ∑ u ∈ Finset.range 5, (Su u).card = 5 + D2.card := by
      have h1 : ∀ u ∈ Finset.range 5, (Su u).card = 1 + if (Su u).card = 2 then 1 else 0 := by
        intro u hu
        have := hSu_ge1 u (Finset.mem_range.mp hu)
        have := hSu_le2 u (Finset.mem_range.mp hu)
        split_ifs <;> omega
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
          smul_eq_mul, mul_one, ← Finset.card_filter]
    have hcard_cases : B.card = 5 ∨ B.card = 6 ∨ B.card = 7 := by omega
    rcases hcard_cases with hB5 | hB6 | hB7
    · -- `B.card = 5` -> `R_5`
      right; right; left
      refine ⟨hB5, ?_⟩
      have hall1 : ∀ u < 5, (Su u).card = 1 := by
        intro u hu
        have h1 := hSu_ge1 u hu; have h2 := hSu_le2 u hu
        by_contra hne1
        have h2' : 2 ≤ (Su u).card := by omega
        have hlt : 5 < ∑ w ∈ Finset.range 5, (Su w).card := by
          calc 5 = ∑ _w ∈ Finset.range 5, 1 := by decide
            _ < ∑ w ∈ Finset.range 5, (Su w).card :=
                Finset.sum_lt_sum (fun w hw => hSu_ge1 w (Finset.mem_range.mp hw))
                  ⟨u, Finset.mem_range.mpr hu, by omega⟩
        omega
      have hx₀_Su0 : x₀ ∈ Su 0 := by simp [Su, crtSlice, hx₀, hc_x₀]
      have hv₀_0 : v₀.val = 0 := by
        have himg0 := hSu_img1 0 (by decide) (hall1 0 (by decide))
        have h0_mem : c x₀ ∈ (Su 0).image c := Finset.mem_image_of_mem c hx₀_Su0
        rw [himg0, Finset.mem_singleton, hc_x₀] at h0_mem
        have := v₀.isLt; omega
      rw [hB_img_bi]
      have hbi_eq : (Finset.range 5).biUnion (fun u => (Su u).image c) =
          (Finset.range 5).biUnion (fun u => {(u * 6 + 0 * 5) % 30}) := by
        refine Finset.biUnion_congr rfl (fun u hu => ?_)
        rw [hSu_img1 u (Finset.mem_range.mp hu) (hall1 u (Finset.mem_range.mp hu)), hv₀_0]
      rw [hbi_eq]
      decide
    · -- `B.card = 6` -> `R_{5:3}`
      right; right; right; left
      refine ⟨hB6, ?_⟩
      have hD2_card1 : D2.card = 1 := by omega
      rcases Finset.card_eq_one.mp hD2_card1 with ⟨u₂, hD2_eq⟩
      have hu₂_mem : u₂ ∈ D2 := by rw [hD2_eq]; exact Finset.mem_singleton_self u₂
      have hu₂_lt : u₂ < 5 := Finset.mem_range.mp (Finset.mem_filter.mp hu₂_mem).1
      have hu₂_c2 : (Su u₂).card = 2 := (Finset.mem_filter.mp hu₂_mem).2
      have hother_c1 : ∀ u ∈ (Finset.range 5).erase u₂, (Su u).card = 1 := by
        intro u hu
        rcases Finset.mem_erase.mp hu with ⟨hne, hrng⟩
        have h1 := hSu_ge1 u (Finset.mem_range.mp hrng)
        have h2 := hSu_le2 u (Finset.mem_range.mp hrng)
        by_contra hne1
        have hc2 : (Su u).card = 2 := by omega
        have hmem : u ∈ D2 := Finset.mem_filter.mpr ⟨hrng, hc2⟩
        rw [hD2_eq, Finset.mem_singleton] at hmem
        exact hne hmem
      have hB_cfg : B.image c = r53Config ⟨u₂, hu₂_lt⟩ v₀ := by
        rw [hB_img_bi]
        have hsplit_r : Finset.range 5 = insert u₂ ((Finset.range 5).erase u₂) :=
          (Finset.insert_erase (Finset.mem_range.mpr hu₂_lt)).symm
        rw [hsplit_r, Finset.biUnion_insert, Finset.union_comm, hSu_img2 u₂ hu₂_lt hu₂_c2]
        dsimp [r53Config]
        congr 1
        rw [← Finset.biUnion_singleton (s := (Finset.range 5).erase u₂)]
        exact Finset.biUnion_congr rfl (fun u hu =>
          hSu_img1 u (Finset.mem_range.mp (Finset.mem_erase.mp hu).2) (hother_c1 u hu))
      rcases r53Config_shift_check ⟨u₂, hu₂_lt⟩ v₀ with ⟨r, hr_mem, hr_eq⟩
      refine ⟨r, Finset.mem_range.mp hr_mem, ?_⟩
      rw [← hr_eq, ← hB_cfg, Finset.image_image]
      rfl
    · -- `B.card = 7` -> `Z_1` or `Z_2`
      have hD2_card2 : D2.card = 2 := by omega
      rcases Finset.card_eq_two.mp hD2_card2 with ⟨ua, ub, huab_ne, hD2_eq⟩
      have hua_mem : ua ∈ D2 := by rw [hD2_eq]; simp
      have hub_mem : ub ∈ D2 := by rw [hD2_eq]; simp
      have hua_lt : ua < 5 := Finset.mem_range.mp (Finset.mem_filter.mp hua_mem).1
      have hub_lt : ub < 5 := Finset.mem_range.mp (Finset.mem_filter.mp hub_mem).1
      have hua_c2 : (Su ua).card = 2 := (Finset.mem_filter.mp hua_mem).2
      have hub_c2 : (Su ub).card = 2 := (Finset.mem_filter.mp hub_mem).2
      have hother_c1 : ∀ u ∈ ((Finset.range 5).erase ua).erase ub, (Su u).card = 1 := by
        intro u hu
        rcases Finset.mem_erase.mp hu with ⟨hne_b, he_a⟩
        rcases Finset.mem_erase.mp he_a with ⟨hne_a, hrng⟩
        have h1 := hSu_ge1 u (Finset.mem_range.mp hrng)
        have h2 := hSu_le2 u (Finset.mem_range.mp hrng)
        by_contra hne1
        have hc2 : (Su u).card = 2 := by omega
        have hmem : u ∈ D2 := Finset.mem_filter.mpr ⟨hrng, hc2⟩
        rw [hD2_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl
        · exact hne_a rfl
        · exact hne_b rfl
      have hB_cfg : B.image c = zConfig ⟨ua, hua_lt⟩ ⟨ub, hub_lt⟩ v₀ := by
        rw [hB_img_bi]
        have hub_in_ea : ub ∈ (Finset.range 5).erase ua :=
          Finset.mem_erase.mpr ⟨huab_ne.symm, Finset.mem_range.mpr hub_lt⟩
        have hsplit1 : Finset.range 5 = insert ua ((Finset.range 5).erase ua) :=
          (Finset.insert_erase (Finset.mem_range.mpr hua_lt)).symm
        have hsplit2 : (Finset.range 5).erase ua = insert ub (((Finset.range 5).erase ua).erase ub) :=
          (Finset.insert_erase hub_in_ea).symm
        rw [hsplit1, hsplit2, Finset.biUnion_insert, Finset.biUnion_insert,
            hSu_img2 ua hua_lt hua_c2, hSu_img2 ub hub_lt hub_c2]
        have hrest_img : (((Finset.range 5).erase ua).erase ub).biUnion (fun u => (Su u).image c) =
            (((Finset.range 5).erase ua).erase ub).image (fun u => (u * 6 + v₀.val * 5) % 30) := by
          rw [← Finset.biUnion_singleton (s := ((Finset.range 5).erase ua).erase ub)]
          exact Finset.biUnion_congr rfl (fun u hu =>
            hSu_img1 u (Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).2)
              (hother_c1 u hu))
        rw [hrest_img]
        exact finset_pair_pair_union_eq _ _ _ _ _
      have hfin_ne : (⟨ua, hua_lt⟩ : Fin 5) ≠ ⟨ub, hub_lt⟩ := fun h => huab_ne (congrArg Fin.val h)
      rcases zConfig_shift_check ⟨ua, hua_lt⟩ ⟨ub, hub_lt⟩ hfin_ne v₀ with
        ⟨r, hr_mem, hr_eq⟩ | ⟨r, hr_mem, hr_eq⟩
      · right; right; right; right; left
        refine ⟨hB7, r, Finset.mem_range.mp hr_mem, ?_⟩
        rw [← hr_eq, ← hB_cfg, Finset.image_image]
        rfl
      · right; right; right; right; right
        refine ⟨hB7, r, Finset.mem_range.mp hr_mem, ?_⟩
        rw [← hr_eq, ← hB_cfg, Finset.image_image]
        rfl
  · -- Case 1: All `c x` are multiples of `5` (`c x = 5 * y x`, `y x < 6`, `IsMinVanishing 6 y B`)
    push Not at hex5
    let y : α → ℕ := fun x => c x / 5
    have hy_mul : ∀ x ∈ B, 5 * y x = c x := fun x hx => Nat.mul_div_cancel' (hex5 x hx)
    have hy_lt : ∀ x ∈ B, y x < 6 := by
      intro x hx; have := hc_lt x hx; have := hy_mul x hx; omega
    have hy_x₀ : y x₀ = 0 := by dsimp [y]; rw [hc_x₀]
    have hmin6 : IsMinVanishing 6 y B := by
      have hdvd_iff : ∀ C ⊆ B,
          (cyclotomic 30 ℚ ∣ ∑ x ∈ C, (X : ℚ[X]) ^ (c x)) ↔
          (cyclotomic 6 ℚ ∣ ∑ x ∈ C, (X : ℚ[X]) ^ (y x)) := by
        intro C hCB
        have hexp : (expand ℚ 5) (∑ x ∈ C, (X : ℚ[X]) ^ (y x)) =
            ∑ x ∈ C, (X : ℚ[X]) ^ (c x) := by
          rw [map_sum]
          refine Finset.sum_congr rfl (fun x hx => ?_)
          rw [map_pow, expand_X, ← pow_mul, hy_mul x (hCB hx)]
        rw [← hexp]
        exact cyclotomic_mul_dvd_expand_iff (d := 6) (g := 5) (by decide) (by decide) _
      refine ⟨⟨hmin.1.1, (hdvd_iff B (Finset.Subset.refl B)).mp hmin.1.2⟩, ?_⟩
      intro B' hB'_ssub hB'_van
      exact hmin.2 B' hB'_ssub ⟨hB'_van.1, (hdvd_iff B' hB'_ssub.1).mpr hB'_van.2⟩
    by_cases hex3 : ∃ x₁ ∈ B, ¬ (3 ∣ y x₁)
    · -- Subcase 1b: Not all `y x` are multiples of `3` -> `R_3` (`{0, 10, 20}`)
      right; left
      have hp3 : Nat.Prime 3 := by decide
      obtain ⟨hcongr, hmain⟩ :=
        minVanishing_coprime_prime_slices (m := 2) (p := 3) (by decide) hp3 (by decide)
          hmin6 hx₀ hy_x₀ hy_lt
      obtain ⟨_, hslice_ne, h3_le_card, _⟩ := hmain hex3
      -- Since `3 ≤ B.card`, no opposite pair `(c a + 15) % 30 = c b` exists in `B`!
      have hno_opp : ∀ a ∈ B, ∀ b ∈ B, (c a + 15) % 30 ≠ c b := by
        intro a ha b hb hopp
        rcases mu30_opposite_pair_eq hmin hc_lt ha hb hopp with ⟨hBeq, hne_ab⟩
        rw [hBeq, Finset.card_pair hne_ab] at h3_le_card
        omega
      -- Thus `3` cannot appear in `y '' B` (since `c x₀ = 0` and `(0 + 15) % 30 = 15 = 5 * 3`)!
      have hcell0_1 : B.filter (fun x => y x = 3) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxB, hy3⟩
        have hcx : c x = 15 := by rw [← hy_mul x hxB, hy3]
        exact hno_opp x₀ hx₀ x hxB (by rw [hc_x₀, hcx])
      have hQ0 : crtSlicePoly B y 2 3 0 =
          C ((B.filter (fun x => y x = 0)).card : ℚ) := by
        dsimp [crtSlicePoly]
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp [hcell0_1]
      have hm0_pos : 0 < (B.filter (fun x => y x = 0)).card :=
        Finset.card_pos.mpr ⟨x₀, Finset.mem_filter.mpr ⟨hx₀, hy_x₀⟩⟩
      -- Show both `y = 2` (`u = 1, v = 0`) and `y = 4` (`u = 2, v = 0`) occur in `B`!
      have hex_v0 : ∀ u ∈ ({1, 2} : Finset ℕ),
          ∃ a ∈ B, y a = (u * 2) % 6 := by
        intro u hu_mem
        have hu_lt : u < 3 := by simp at hu_mem; omega
        by_contra hnone
        push Not at hnone
        have hcell_u0 : B.filter (fun x => y x = (u * 2 + 0 * 3) % (2 * 3)) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hxB, hyx⟩
          exact hnone x hxB (by simpa using hyx)
        have hQu : crtSlicePoly B y 2 3 u =
            C ((B.filter (fun x => y x = (u * 2 + 3) % 6)).card : ℚ) * (X : ℚ[X]) := by
          dsimp [crtSlicePoly]
          rw [Finset.sum_range_succ, Finset.sum_range_one, hcell_u0]
          simp
        have hdvd_diff : cyclotomic 2 ℚ ∣ (crtSlicePoly B y 2 3 u - crtSlicePoly B y 2 3 0) := by
          have hrem := hcongr u hu_lt 0 (by decide)
          have h1 := (modByMonic_cyclotomic_deg_and_dvd (by decide : 0 < 2) (crtSlicePoly B y 2 3 u)).2
          have h2 := (modByMonic_cyclotomic_deg_and_dvd (by decide : 0 < 2) (crtSlicePoly B y 2 3 0)).2
          rw [← hrem] at h2
          simpa using dvd_sub h1 h2
        rw [cyclotomic_two, hQu, hQ0] at hdvd_diff
        rcases hdvd_diff with ⟨K, hK⟩
        have hev := congrArg (eval (-1 : ℚ)) hK
        simp at hev
        have hsum_neg : -((B.filter (fun x => y x = (u * 2 + 3) % 6)).card : ℚ) -
            ((B.filter (fun x => y x = 0)).card : ℚ) < 0 := by
          have hpos : (0 : ℚ) < ((B.filter (fun x => y x = 0)).card : ℚ) := Nat.cast_pos.mpr hm0_pos
          have hnn : (0 : ℚ) ≤ ((B.filter (fun x => y x = (u * 2 + 3) % 6)).card : ℚ) := Nat.cast_nonneg _
          linarith
        linarith
      obtain ⟨a₁, ha₁B, hya₁⟩ := hex_v0 1 (by simp)
      obtain ⟨a₂, ha₂B, hya₂⟩ := hex_v0 2 (by simp)
      have hca₁ : c a₁ = 10 := by rw [← hy_mul a₁ ha₁B, hya₁]
      have hca₂ : c a₂ = 20 := by rw [← hy_mul a₂ ha₂B, hya₂]
      have h01 : x₀ ≠ a₁ := fun h => by rw [h, hca₁] at hc_x₀; omega
      have h02 : x₀ ≠ a₂ := fun h => by rw [h, hca₂] at hc_x₀; omega
      have h12 : a₁ ≠ a₂ := fun h => by rw [h, hca₂] at hca₁; omega
      have hvan3 : IsVanishingSub 30 c ({x₀, a₁, a₂} : Finset α) := by
        refine ⟨⟨x₀, by simp⟩, ?_⟩
        rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12,
            hc_x₀, hca₁, hca₂, pow_zero, ← add_assoc]
        exact cyclotomic_30_dvd_one_add_X10_add_X20
      have hsub3 : ({x₀, a₁, a₂} : Finset α) ⊆ B := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hBeq3 : B = {x₀, a₁, a₂} := by
        by_contra hne
        exact hmin.2 {x₀, a₁, a₂} (Finset.ssubset_iff_subset_ne.mpr ⟨hsub3, Ne.symm hne⟩) hvan3
      rw [hBeq3]
      refine ⟨?_, ?_⟩
      · rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
      · simp [hc_x₀, hca₁, hca₂]
    · -- Subcase 1a: All `y x` are multiples of `3` (`c x ∈ {0, 15}`) -> `R_2` (`{0, 15}`)
      left
      push Not at hex3
      have hex15 : ∃ x₁ ∈ B, c x₁ = 15 := by
        by_contra hall0
        push Not at hall0
        have hc0 : ∀ x ∈ B, c x = 0 := by
          intro x hx
          have h1 := hy_mul x hx; have h2 := hy_lt x hx
          rcases hex3 x hx with ⟨k, hk⟩
          have := hall0 x hx
          omega
        have hsum : ∑ x ∈ B, (X : ℚ[X]) ^ (c x) = C (B.card : ℚ) := by
          calc ∑ x ∈ B, (X : ℚ[X]) ^ (c x)
              = ∑ _x ∈ B, (1 : ℚ[X]) := Finset.sum_congr rfl (fun x hx => by rw [hc0 x hx, pow_zero])
            _ = C (B.card : ℚ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, map_natCast]
        have hdvd := hmin.1.2
        rw [hsum] at hdvd
        have hne0 : (C (B.card : ℚ) : ℚ[X]) ≠ 0 := by
          rw [Ne, C_eq_zero, Nat.cast_eq_zero]; exact hmin.1.1.card_pos.ne'
        have hdeg := natDegree_le_of_dvd hdvd hne0
        rw [natDegree_cyclotomic, natDegree_C] at hdeg
        have : 0 < (30 : ℕ).totient := Nat.totient_pos.mpr (by decide)
        omega
      rcases hex15 with ⟨x₁, hx₁B, hcx₁⟩
      rcases mu30_opposite_pair_eq hmin hc_lt hx₀ hx₁B (by rw [hc_x₀, hcx₁]) with ⟨hBeq, hne01⟩
      rw [hBeq]
      exact ⟨Finset.card_pair hne01, by simp [hc_x₀, hcx₁]⟩
/-- Helper for composing modular shifts when `30 * g = s`. -/
lemma mod_mul_30_shift_eq {g u r₀ bx r' : ℕ} (hg : 0 < g)
    (_hu : u < 30 * g) (hr₀ : r₀ < 30 * g) (hbx : bx < 30) (hr' : r' < 30)
    (h1 : (u + 30 * g - r₀) % (30 * g) = g * bx) :
    (u + 30 * g - (r₀ + g * r') % (30 * g)) % (30 * g) = g * ((bx + 30 - r') % 30) := by
  let s := 30 * g
  have hs_pos : 0 < s := by dsimp [s]; omega
  have : NeZero s := ⟨hs_pos.ne'⟩
  have hlhs_lt : (u + s - (r₀ + g * r') % s) % s < s := Nat.mod_lt _ hs_pos
  have hrhs_lt : g * ((bx + 30 - r') % 30) < s := by
    have hlt30 : (bx + 30 - r') % 30 < 30 := Nat.mod_lt _ (by decide)
    dsimp [s]; nlinarith
  have hz1 : (((u + s - r₀) % s : ℕ) : ZMod s) = ((g * bx : ℕ) : ZMod s) := by rw [h1]
  have hu_sub_r0 : (u : ZMod s) - (r₀ : ZMod s) = (g : ZMod s) * (bx : ZMod s) := by
    rw [ZMod.natCast_mod] at hz1
    have hle : r₀ ≤ u + s := by omega
    rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero, Nat.cast_mul] at hz1
    exact hz1
  have hz_lhs : (((u + s - (r₀ + g * r') % s) % s : ℕ) : ZMod s) =
      (g : ZMod s) * ((bx : ZMod s) - (r' : ZMod s)) := by
    rw [ZMod.natCast_mod]
    have hle : (r₀ + g * r') % s ≤ u + s := by
      have := Nat.mod_lt (r₀ + g * r') hs_pos; omega
    rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_mod,
        Nat.cast_add, Nat.cast_mul]
    calc (u : ZMod s) - ((r₀ : ZMod s) + (g : ZMod s) * (r' : ZMod s))
        = ((u : ZMod s) - (r₀ : ZMod s)) - (g : ZMod s) * (r' : ZMod s) := by ring
      _ = (g : ZMod s) * (bx : ZMod s) - (g : ZMod s) * (r' : ZMod s) := by rw [hu_sub_r0]
      _ = (g : ZMod s) * ((bx : ZMod s) - (r' : ZMod s)) := by ring
  have hz_rhs : ((g * ((bx + 30 - r') % 30) : ℕ) : ZMod s) =
      (g : ZMod s) * ((bx : ZMod s) - (r' : ZMod s)) := by
    let w := bx + 30 - r'
    have hgw : g * (w % 30) + s * (w / 30) = g * w := by
      dsimp [s]
      have hdm := Nat.div_add_mod w 30
      nlinarith
    have hcast_gw : ((g * (w % 30) : ℕ) : ZMod s) = ((g * w : ℕ) : ZMod s) := by
      rw [← hgw]
      push_cast
      have hs0 : (s : ZMod s) = 0 := ZMod.natCast_self s
      rw [hs0]
      ring
    rw [hcast_gw, Nat.cast_mul]
    dsimp [w]
    have hle' : r' ≤ bx + 30 := by omega
    rw [Nat.cast_sub hle', Nat.cast_add]
    have h30g : (g : ZMod s) * (30 : ZMod s) = 0 := by
      have : ((30 * g : ℕ) : ZMod s) = 0 := ZMod.natCast_self s
      push_cast at this
      linear_combination this
    calc (g : ZMod s) * ((bx : ZMod s) + 30 - (r' : ZMod s))
        = (g : ZMod s) * ((bx : ZMod s) - (r' : ZMod s)) + (g : ZMod s) * 30 := by ring
      _ = (g : ZMod s) * ((bx : ZMod s) - (r' : ZMod s)) := by rw [h30g, add_zero]
  have hz_eq : (((u + s - (r₀ + g * r') % s) % s : ℕ) : ZMod s) =
      ((g * ((bx + 30 - r') % 30) : ℕ) : ZMod s) := hz_lhs.trans hz_rhs.symm
  have hv := congrArg ZMod.val hz_eq
  rwa [ZMod.val_natCast_of_lt hlhs_lt, ZMod.val_natCast_of_lt hrhs_lt] at hv

/-- **Full Classification of Minimal `Φ_s`-Vanishing Blocks of Weight `≤ 7`**:
Every minimal `Φ_s`-vanishing block `B` (`1 < s`, `B.card ≤ 7`) has one of the 7 types
`R_2, R_3, R_5, R_7, R_{5:3}, Z_1, Z_2`. -/
theorem classify_minVanishing_le_7 {α : Type*} {s : ℕ} (hs : 1 < s) {e : α → ℕ}
    {B : Finset α} (hcard : B.card ≤ 7) (hmin : IsMinVanishing s e B) :
    IsRpBlock 2 s e B ∨
    IsRpBlock 3 s e B ∨
    IsRpBlock 5 s e B ∨
    IsRpBlock 7 s e B ∨
    IsTemplate30Block templateR53 s e B ∨
    IsTemplate30Block templateZ1 s e B ∨
    IsTemplate30Block templateZ2 s e B := by
  rcases hmin.1.1 with ⟨x₀, hx₀⟩
  obtain ⟨g, d, b, hg_pos, hd_gt1, hdg, hb_x₀, hb_lt, hb_shift, hmin_d, hprim⟩ :=
    exists_primitive_reduction hs hmin hx₀
  have hs_pos : 0 < s := by omega
  rcases primitive_block_7_or_dvd_30 hd_gt1 hcard hmin_d hx₀ hb_x₀ hb_lt hprim with
    ⟨hd7, hB7, himg7⟩ | hd_dvd30
  · -- `R_7`
    right; right; right; left
    have h7_dvd_s : 7 ∣ s := ⟨g, by rw [← hdg, hd7]⟩
    have hg_eq : s / 7 = g := by
      rw [← hdg, hd7, Nat.mul_div_cancel_left g (by decide : 0 < 7)]
    refine ⟨by decide, h7_dvd_s, hB7, e x₀ % s, Nat.mod_lt _ hs_pos, ?_⟩
    rw [hg_eq, ← himg7, Finset.image_image]
    refine Finset.image_congr (fun x hx => hb_shift x hx)
  · -- `d ∣ 30`: lift by `k = 30 / d` to `IsMinVanishing 30 c B`
    let k := 30 / d
    have hdk : d * k = 30 := Nat.mul_div_cancel' hd_dvd30
    have hdk_cases :
        (d = 2 ∧ k = 15) ∨ (d = 3 ∧ k = 10) ∨ (d = 5 ∧ k = 6) ∨
        (d = 6 ∧ k = 5) ∨ (d = 10 ∧ k = 3) ∨ (d = 15 ∧ k = 2) ∨ (d = 30 ∧ k = 1) := by
      have hd_mem : d ∈ (30 : ℕ).divisors := Nat.mem_divisors.mpr ⟨hd_dvd30, by decide⟩
      have hdiv30 : (30 : ℕ).divisors = {1, 2, 3, 5, 6, 10, 15, 30} := by decide
      rw [hdiv30] at hd_mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd_mem
      rcases hd_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · omega
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))
    have hk_pos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h0 | hpos
      · rw [h0, mul_zero] at hdk; omega
      · exact hpos
    let c : α → ℕ := fun x => k * b x
    have hc_x₀ : c x₀ = 0 := by dsimp [c]; rw [hb_x₀, mul_zero]
    have hc_lt : ∀ x ∈ B, c x < 30 := by
      intro x hx; dsimp [c]; have := hb_lt x hx; nlinarith
    have hmin30 : IsMinVanishing 30 c B := by
      have hdvd_iff : ∀ C ⊆ B,
          (cyclotomic d ℚ ∣ ∑ x ∈ C, (X : ℚ[X]) ^ (b x)) ↔
          (cyclotomic 30 ℚ ∣ ∑ x ∈ C, (X : ℚ[X]) ^ (c x)) := by
        intro C _
        rw [← hdk, ← cyclotomic_mul_dvd_expand_iff (by omega) hk_pos]
        have hexp : (expand ℚ k) (∑ x ∈ C, (X : ℚ[X]) ^ (b x)) =
            ∑ x ∈ C, (X : ℚ[X]) ^ (c x) := by
          rw [map_sum]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [map_pow, expand_X, ← pow_mul]
        rw [hexp]
      refine ⟨⟨hmin_d.1.1, (hdvd_iff B (Finset.Subset.refl B)).mp hmin_d.1.2⟩, ?_⟩
      intro B' hB'_ssub hB'_van
      exact hmin_d.2 B' hB'_ssub ⟨hB'_van.1, (hdvd_iff B' hB'_ssub.1).mpr hB'_van.2⟩
    -- Helper when `T ∈ {templateR53, templateZ1, templateZ2}` has two consecutive integers `t₀, t₀ + 1`
    have htemplate_case : ∀ (T : Finset ℕ) (t₀ : ℕ),
        t₀ ∈ T → (t₀ + 1) ∈ T → B.card = T.card →
        (∃ r' < 30, B.image (fun x => (c x + 30 - r') % 30) = T) →
        IsTemplate30Block T s e B := by
      intro T t₀ _ _ hBT ⟨r', hr'_lt, himgT⟩
      have ht₀_img : t₀ ∈ B.image (fun x => (c x + 30 - r') % 30) := by rwa [himgT]
      have ht₁_img : t₀ + 1 ∈ B.image (fun x => (c x + 30 - r') % 30) := by rwa [himgT]
      rcases Finset.mem_image.mp ht₀_img with ⟨xa, -, hca⟩
      rcases Finset.mem_image.mp ht₁_img with ⟨xb, -, hcb⟩
      have hdk30 : d = 30 ∧ k = 1 := by
        dsimp [c] at hca hcb
        rcases hdk_cases with ⟨hd, hk⟩ | ⟨hd, hk⟩ | ⟨hd, hk⟩ | ⟨hd, hk⟩ |
          ⟨hd, hk⟩ | ⟨hd, hk⟩ | ⟨hd, hk⟩
        · rw [hk] at hca hcb; omega
        · rw [hk] at hca hcb; omega
        · rw [hk] at hca hcb; omega
        · rw [hk] at hca hcb; omega
        · rw [hk] at hca hcb; omega
        · rw [hk] at hca hcb; omega
        · exact ⟨hd, hk⟩
      have hd30 : d = 30 := hdk30.1
      have hk1 : k = 1 := hdk30.2
      have h30g : 30 * g = s := by rw [← hd30, hdg]
      have h30_dvd_s : 30 ∣ s := ⟨g, h30g.symm⟩
      have hg_eq : s / 30 = g := by rw [← h30g, Nat.mul_div_cancel_left g (by decide : 0 < 30)]
      let rf := (e x₀ % s + g * r') % s
      refine ⟨h30_dvd_s, hBT, rf, Nat.mod_lt _ hs_pos, ?_⟩
      rw [hg_eq, ← himgT, Finset.image_image]
      refine Finset.image_congr (fun x hx => ?_)
      have hbs : (e x % (30 * g) + 30 * g - e x₀ % (30 * g)) % (30 * g) = g * b x := by
        simpa [h30g] using hb_shift x hx
      have hmod_eq := mod_mul_30_shift_eq hg_pos
        (h30g ▸ Nat.mod_lt (e x) hs_pos) (h30g ▸ Nat.mod_lt (e x₀) hs_pos)
        (hd30 ▸ hb_lt x hx) hr'_lt hbs
      dsimp [rf, c]
      rw [hk1, one_mul]
      simpa [h30g] using hmod_eq
    rcases classify_mu30_block hcard hmin30 hx₀ hc_x₀ hc_lt with
      ⟨hB2, himg2⟩ | ⟨hB3, himg3⟩ | ⟨hB5, himg5⟩ | ⟨hB6, hsh6⟩ | ⟨hB7, hsh7a⟩ | ⟨hB7, hsh7b⟩
    · -- `R_2`
      left
      have hc_mem : ∀ x ∈ B, k * b x = 0 ∨ k * b x = 15 := by
        intro x hx
        have hm : c x ∈ ({0, 15} : Finset ℕ) := by rw [← himg2]; exact Finset.mem_image_of_mem c hx
        simpa [c] using hm
      have hd2 : d = 2 ∧ k = 15 := by
        rcases hdk_cases with ⟨hd, hk⟩ | ⟨hd, hk⟩ | ⟨hd, hk⟩ | ⟨hd, hk⟩ |
          ⟨hd, hk⟩ | ⟨hd, hk⟩ | ⟨hd, hk⟩
        · exact ⟨hd, hk⟩
        · obtain ⟨x, hx, hnot⟩ := hprim 3 (by decide) (by rw [hd]); have := hc_mem x hx; rw [hk] at this; omega
        · obtain ⟨x, hx, hnot⟩ := hprim 5 (by decide) (by rw [hd]); have := hc_mem x hx; rw [hk] at this; omega
        · obtain ⟨x, hx, hnot⟩ := hprim 3 (by decide) (by rw [hd]; decide); have := hc_mem x hx; rw [hk] at this; omega
        · obtain ⟨x, hx, hnot⟩ := hprim 5 (by decide) (by rw [hd]; decide); have := hc_mem x hx; rw [hk] at this; omega
        · obtain ⟨x, hx, hnot⟩ := hprim 3 (by decide) (by rw [hd]; decide); have := hc_mem x hx; rw [hk] at this; omega
        · obtain ⟨x, hx, hnot⟩ := hprim 3 (by decide) (by rw [hd]; decide); have := hc_mem x hx; rw [hk] at this; omega
      have himg_b : B.image b = Finset.range 2 := by
        ext v
        simp only [Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨x, hx, rfl⟩
          have hlt := hb_lt x hx; rw [hd2.1] at hlt; exact hlt
        · intro hv
          have hv15 : 15 * v ∈ B.image c := by
            rw [himg2]
            have : v = 0 ∨ v = 1 := by omega
            rcases this with rfl | rfl <;> simp
          rcases Finset.mem_image.mp hv15 with ⟨x, hx, hcx⟩
          dsimp [c] at hcx; rw [hd2.2] at hcx
          exact ⟨x, hx, by omega⟩
      have h2_s : 2 ∣ s := ⟨g, by rw [← hdg, hd2.1]⟩
      have hg_eq : s / 2 = g := by rw [← hdg, hd2.1, Nat.mul_div_cancel_left g (by decide : 0 < 2)]
      refine ⟨by decide, h2_s, hB2, e x₀ % s, Nat.mod_lt _ hs_pos, ?_⟩
      rw [hg_eq, ← himg_b, Finset.image_image]
      exact Finset.image_congr (fun x hx => hb_shift x hx)
    · -- `R_3`
      right; left
      have hc_mem : ∀ x ∈ B, k * b x = 0 ∨ k * b x = 10 ∨ k * b x = 20 := by
        intro x hx
        have hm : c x ∈ ({0, 10, 20} : Finset ℕ) := by rw [← himg3]; exact Finset.mem_image_of_mem c hx
        simpa [c] using hm
      have hd3 : d = 3 ∧ k = 10 := by
        rcases hdk_cases with ⟨hd, hk⟩ | ⟨hd, hk⟩ | ⟨hd, hk⟩ | ⟨hd, hk⟩ |
          ⟨hd, hk⟩ | ⟨hd, hk⟩ | ⟨hd, hk⟩
        · obtain ⟨x, hx, hnot⟩ := hprim 2 (by decide) (by rw [hd]); have := hc_mem x hx; rw [hk] at this; omega
        · exact ⟨hd, hk⟩
        · obtain ⟨x, hx, hnot⟩ := hprim 5 (by decide) (by rw [hd]); have := hc_mem x hx; rw [hk] at this; omega
        · obtain ⟨x, hx, hnot⟩ := hprim 2 (by decide) (by rw [hd]; decide); have := hc_mem x hx; rw [hk] at this; omega
        · obtain ⟨x, hx, hnot⟩ := hprim 2 (by decide) (by rw [hd]; decide); have := hc_mem x hx; rw [hk] at this; omega
        · obtain ⟨x, hx, hnot⟩ := hprim 5 (by decide) (by rw [hd]; decide); have := hc_mem x hx; rw [hk] at this; omega
        · obtain ⟨x, hx, hnot⟩ := hprim 2 (by decide) (by rw [hd]; decide); have := hc_mem x hx; rw [hk] at this; omega
      have himg_b : B.image b = Finset.range 3 := by
        ext v
        simp only [Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨x, hx, rfl⟩
          have hlt := hb_lt x hx; rw [hd3.1] at hlt; exact hlt
        · intro hv
          have hv10 : 10 * v ∈ B.image c := by
            rw [himg3]
            have : v = 0 ∨ v = 1 ∨ v = 2 := by omega
            rcases this with rfl | rfl | rfl <;> simp
          rcases Finset.mem_image.mp hv10 with ⟨x, hx, hcx⟩
          dsimp [c] at hcx; rw [hd3.2] at hcx
          exact ⟨x, hx, by omega⟩
      have h3_s : 3 ∣ s := ⟨g, by rw [← hdg, hd3.1]⟩
      have hg_eq : s / 3 = g := by rw [← hdg, hd3.1, Nat.mul_div_cancel_left g (by decide : 0 < 3)]
      refine ⟨by decide, h3_s, hB3, e x₀ % s, Nat.mod_lt _ hs_pos, ?_⟩
      rw [hg_eq, ← himg_b, Finset.image_image]
      exact Finset.image_congr (fun x hx => hb_shift x hx)
    · -- `R_5`
      right; right; left
      have hc_mem : ∀ x ∈ B,
          k * b x = 0 ∨ k * b x = 6 ∨ k * b x = 12 ∨ k * b x = 18 ∨ k * b x = 24 := by
        intro x hx
        have hm : c x ∈ ({0, 6, 12, 18, 24} : Finset ℕ) := by
          rw [← himg5]; exact Finset.mem_image_of_mem c hx
        simpa [c] using hm
      have hd5 : d = 5 ∧ k = 6 := by
        rcases hdk_cases with ⟨hd, hk⟩ | ⟨hd, hk⟩ | ⟨hd, hk⟩ | ⟨hd, hk⟩ |
          ⟨hd, hk⟩ | ⟨hd, hk⟩ | ⟨hd, hk⟩
        · obtain ⟨x, hx, hnot⟩ := hprim 2 (by decide) (by rw [hd]); have := hc_mem x hx; rw [hk] at this; omega
        · obtain ⟨x, hx, hnot⟩ := hprim 3 (by decide) (by rw [hd]); have := hc_mem x hx; rw [hk] at this; omega
        · exact ⟨hd, hk⟩
        · obtain ⟨x, hx, hnot⟩ := hprim 2 (by decide) (by rw [hd]; decide); have := hc_mem x hx; rw [hk] at this; omega
        · obtain ⟨x, hx, hnot⟩ := hprim 2 (by decide) (by rw [hd]; decide); have := hc_mem x hx; rw [hk] at this; omega
        · obtain ⟨x, hx, hnot⟩ := hprim 3 (by decide) (by rw [hd]; decide); have := hc_mem x hx; rw [hk] at this; omega
        · obtain ⟨x, hx, hnot⟩ := hprim 2 (by decide) (by rw [hd]; decide); have := hc_mem x hx; rw [hk] at this; omega
      have himg_b : B.image b = Finset.range 5 := by
        ext v
        simp only [Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨x, hx, rfl⟩
          have hlt := hb_lt x hx; rw [hd5.1] at hlt; exact hlt
        · intro hv
          have hv6 : 6 * v ∈ B.image c := by
            rw [himg5]
            have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by omega
            rcases this with rfl | rfl | rfl | rfl | rfl <;> simp
          rcases Finset.mem_image.mp hv6 with ⟨x, hx, hcx⟩
          dsimp [c] at hcx; rw [hd5.2] at hcx
          exact ⟨x, hx, by omega⟩
      have h5_s : 5 ∣ s := ⟨g, by rw [← hdg, hd5.1]⟩
      have hg_eq : s / 5 = g := by rw [← hdg, hd5.1, Nat.mul_div_cancel_left g (by decide : 0 < 5)]
      refine ⟨by decide, h5_s, hB5, e x₀ % s, Nat.mod_lt _ hs_pos, ?_⟩
      rw [hg_eq, ← himg_b, Finset.image_image]
      exact Finset.image_congr (fun x hx => hb_shift x hx)
    · -- `R_{5:3}`
      right; right; right; right; left
      exact htemplate_case templateR53 5 (by decide) (by decide) (by rw [hB6]; decide) hsh6
    · -- `Z_1`
      right; right; right; right; right; left
      exact htemplate_case templateZ1 0 (by decide) (by decide) (by rw [hB7]; decide) hsh7a
    · -- `Z_2`
      right; right; right; right; right; right
      exact htemplate_case templateZ2 0 (by decide) (by decide) (by rw [hB7]; decide) hsh7b

/-- **Lemma 4.1 (Fibre Types Are Anchored)**:
If `s ∣ N` and `A` partitions into pairwise-disjoint blocks `B ∈ P` all of type `R_p` for one
prime `p`, then `s' ∈ cyclotomicDivisors N A` for every `s' ∣ s` with `1 < s'` and
`s'.factorization p = s.factorization p` (in particular, `p ^ (s.factorization p) ∈ S_N(A)`). -/
lemma cyclotomicDivisors_of_all_rp_blocks {N s p : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (hs_dvd : s ∣ N) (P : Finset (Finset (ZMod N)))
    (hdisj : (P : Set (Finset (ZMod N))).PairwiseDisjoint id)
    (hunion : P.biUnion id = A)
    (hall : ∀ B ∈ P, IsRpBlock p s ZMod.val B)
    {s' : ℕ} (hs'_dvd : s' ∣ s) (hs'_gt1 : 1 < s')
    (hvp : s'.factorization p = s.factorization p) :
    s' ∈ cyclotomicDivisors N A := by
  have hN : 0 < N := NeZero.pos N
  have hs_pos : 0 < s := Nat.pos_of_dvd_of_pos hs_dvd hN
  have hs'_pos : 0 < s' := by omega
  refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_trans hs'_dvd hs_dvd, hN.ne'⟩, hs'_gt1, ?_⟩
  rw [cyclotomic_int_dvd_iff_rat]
  have hmap : (maskPoly A).map (Int.castRingHom ℚ) =
      ∑ B ∈ P, ∑ a ∈ B, (X : ℚ[X]) ^ a.val := by
    unfold maskPoly
    rw [← hunion, Finset.sum_biUnion hdisj, Polynomial.map_sum]
    refine Finset.sum_congr rfl (fun B _ => ?_)
    simp [Polynomial.map_sum]
  rw [hmap]
  refine Finset.dvd_sum (fun B hB => ?_)
  obtain ⟨hp, hp_s, hB_card, r, hr_lt, himg⟩ := hall B hB
  let f : ZMod N → ℕ := fun a => (a.val % s + s - r) % s
  have hf_inj : Set.InjOn f (B : Set (ZMod N)) := by
    apply Finset.injOn_of_card_image_eq
    rw [himg, Finset.card_image_of_injOn, Finset.card_range, hB_card]
    intro j₁ _ j₂ _ heq
    have hsp_pos : 0 < s / p := Nat.div_pos (Nat.le_of_dvd hs_pos hp_s) hp.pos
    exact Nat.eq_of_mul_eq_mul_left hsp_pos heq
  have hPhi_Xs : cyclotomic s' ℚ ∣ ((X : ℚ[X]) ^ s - 1) := by
    rw [← prod_cyclotomic_eq_X_pow_sub_one hs_pos ℚ]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨hs'_dvd, hs_pos.ne'⟩)
  have hshift_mod : ((X : ℚ[X]) ^ s - 1) ∣
      ((∑ a ∈ B, (X : ℚ[X]) ^ (f a)) * (X : ℚ[X]) ^ r - ∑ a ∈ B, (X : ℚ[X]) ^ a.val) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum (fun a _ => ?_)
    rw [← pow_add]
    have hadd_mod : (f a + r) % s = a.val % s := by
      dsimp [f]
      have : (a.val % s + s - r) + r = a.val % s + s := by omega
      rw [Nat.mod_add_mod, this, Nat.add_mod_right, Nat.mod_mod]
    have h1 := X_pow_sub_X_pow_mod_dvd_rat (m := s) (f a + r)
    have h2 := X_pow_sub_X_pow_mod_dvd_rat (m := s) a.val
    rw [hadd_mod] at h1
    simpa using dvd_sub h1 h2
  have hsum_f : ∑ a ∈ B, (X : ℚ[X]) ^ (f a) =
      ∑ j ∈ Finset.range p, ((X : ℚ[X]) ^ (s / p)) ^ j := by
    have h1 : ∑ a ∈ B, (X : ℚ[X]) ^ (f a) = ∑ y ∈ B.image f, (X : ℚ[X]) ^ y :=
      (Finset.sum_image (fun x hx y hy h => hf_inj hx hy h)).symm
    rw [h1, himg, Finset.sum_image]
    · refine Finset.sum_congr rfl (fun j _ => by rw [← pow_mul])
    · intro j₁ _ j₂ _ heq
      have hsp_pos : 0 < s / p := Nat.div_pos (Nat.le_of_dvd hs_pos hp_s) hp.pos
      exact Nat.eq_of_mul_eq_mul_left hsp_pos heq
  have hgeom : (∑ j ∈ Finset.range p, ((X : ℚ[X]) ^ (s / p)) ^ j) * ((X : ℚ[X]) ^ (s / p) - 1) =
      (X : ℚ[X]) ^ s - 1 := by
    rw [geom_sum_mul, ← pow_mul, Nat.div_mul_cancel hp_s]
  have hsp_pos : 0 < s / p := Nat.div_pos (Nat.le_of_dvd hs_pos hp_s) hp.pos
  have hnot_dvd_sp : ¬ (s' ∣ s / p) := by
    intro hdvd_sp
    let e := s.factorization p
    have he_ge1 : 1 ≤ e := (hp.pow_dvd_iff_le_factorization hs_pos.ne').mp (by simpa using hp_s)
    have hpe_s' : p ^ e ∣ s' := by
      dsimp [e]; rw [← hvp]; exact Nat.ordProj_dvd s' p
    have hpe_sp : p ^ e ∣ s / p := dvd_trans hpe_s' hdvd_sp
    have hpe1_s : p ^ (e + 1) ∣ s := by
      rcases hpe_sp with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hsp_mul : (s / p) * p = s := Nat.div_mul_cancel hp_s
      calc s = (s / p) * p := hsp_mul.symm
        _ = (p ^ e * k) * p := by rw [hk]
        _ = p ^ (e + 1) * k := by rw [pow_succ]; ring
    have hle := (hp.pow_dvd_iff_le_factorization hs_pos.ne').mp hpe1_s
    dsimp [e] at hle; omega
  have hcop_sp : IsCoprime (cyclotomic s' ℚ) ((X : ℚ[X]) ^ (s / p) - 1) := by
    rw [← prod_cyclotomic_eq_X_pow_sub_one hsp_pos ℚ]
    refine IsCoprime.prod_right (fun d hd => ?_)
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have hne : s' ≠ d := fun h => hnot_dvd_sp (h ▸ (Nat.mem_divisors.mp hd).1)
    exact isCoprime_cyclotomic_rat hs'_pos hd_pos hne
  have hdvd_geom : cyclotomic s' ℚ ∣ ∑ a ∈ B, (X : ℚ[X]) ^ (f a) := by
    rw [hsum_f]
    rw [← hgeom] at hPhi_Xs
    exact hcop_sp.dvd_of_dvd_mul_right hPhi_Xs
  have hdvd_mul : cyclotomic s' ℚ ∣ (∑ a ∈ B, (X : ℚ[X]) ^ (f a)) * (X : ℚ[X]) ^ r :=
    dvd_mul_of_dvd_left hdvd_geom _
  simpa using dvd_sub hdvd_mul (dvd_trans hPhi_Xs hshift_mod)
/-! ## 14. Lemma 4.2 (Modular Form) and Prime-Power Exclusions for `R_{5:3}, Z_1, Z_2` -/

lemma mod_pow_eq_of_le {p k e x y : ℕ} (hle : k ≤ e) (heq : x % p ^ e = y % p ^ e) :
    x % p ^ k = y % p ^ k := by
  have hdvd : p ^ k ∣ p ^ e := Nat.pow_dvd_pow p hle
  rw [← Nat.mod_mod_of_dvd x hdvd, ← Nat.mod_mod_of_dvd y hdvd, heq]

lemma zmod_natCast_eq_iff_mod_eq {m a b : ℕ} [NeZero m] :
    ((a : ℕ) : ZMod m) = ((b : ℕ) : ZMod m) ↔ a % m = b % m := by
  constructor
  · intro h
    have hv := congrArg ZMod.val h
    rwa [ZMod.val_natCast, ZMod.val_natCast] at hv
  · intro h
    rw [← ZMod.natCast_mod a m, ← ZMod.natCast_mod b m, h]

lemma mod_shift_eq_iff_int_dvd {m s r a b : ℕ} (hm_pos : 0 < m) (hm_s : m ∣ s) (hr : r < s) :
    a % m = b % m ↔
      (m : ℤ) ∣ ((((a % s + s - r) % s : ℕ) : ℤ) - (((b % s + s - r) % s : ℕ) : ℤ)) := by
  have : NeZero m := ⟨hm_pos.ne'⟩
  have hcast_f : ∀ x : ℕ, (((x % s + s - r) % s : ℕ) : ZMod m) =
      (x : ZMod m) - (r : ZMod m) := by
    intro x
    have hmod_s : ∀ y : ℕ, ((y % s : ℕ) : ZMod m) = (y : ZMod m) := by
      intro y
      have hdm : s * (y / s) + y % s = y := Nat.div_add_mod y s
      have h0 : ((s : ℕ) : ZMod m) = 0 := natCast_zmod_zero_of_dvd hm_s
      have hc := congrArg (fun n : ℕ => (n : ZMod m)) hdm
      simpa [Nat.cast_add, Nat.cast_mul, h0] using hc
    rw [hmod_s ((x % s + s - r)), Nat.cast_sub (by omega : r ≤ x % s + s), Nat.cast_add,
        hmod_s x, natCast_zmod_zero_of_dvd hm_s, add_zero]
  rw [← zmod_natCast_eq_iff_mod_eq (m := m), ← ZMod.intCast_zmod_eq_zero_iff_dvd,
      Int.cast_sub, Int.cast_natCast, Int.cast_natCast, hcast_f a, hcast_f b]
  constructor
  · intro h; rw [h, sub_self]
  · intro h; linear_combination h

/-- **Lemma 4.2 Part 1 (Modular Form for `R_p` Blocks)**:
In an `R_p` block `B` at scale `s` (`1 < s`), let `e_p = s.factorization p`. Then `1 ≤ e_p`,
all points of `B` agree mod `p ^ (e_p - 1)`, distinct points of `B` disagree mod `p ^ e_p`,
and for any prime `q ≠ p`, all points of `B` agree mod `q ^ (s.factorization q)`. -/
lemma rp_block_prime_pow_congruences {N p s : ℕ} (hs_gt1 : 1 < s) {B : Finset (ZMod N)}
    (hB : IsRpBlock p s ZMod.val B) :
    let ep := s.factorization p
    1 ≤ ep ∧
    (∀ a ∈ B, ∀ a' ∈ B, a.val % p ^ (ep - 1) = a'.val % p ^ (ep - 1)) ∧
    (∀ a ∈ B, ∀ a' ∈ B, a ≠ a' → a.val % p ^ ep ≠ a'.val % p ^ ep) ∧
    (∀ q : ℕ, q.Prime → q ≠ p →
      ∀ a ∈ B, ∀ a' ∈ B, a.val % q ^ (s.factorization q) = a'.val % q ^ (s.factorization q)) := by
  obtain ⟨hp, hp_s, hB_card, r, hr_lt, himg⟩ := hB
  have hs_pos : 0 < s := by omega
  let ep := s.factorization p
  have hep_ge1 : 1 ≤ ep :=
    (hp.pow_dvd_iff_le_factorization hs_pos.ne').mp (by simpa using hp_s)
  let f : ZMod N → ℕ := fun a => (a.val % s + s - r) % s
  have hsp_pos : 0 < s / p := Nat.div_pos (Nat.le_of_dvd hs_pos hp_s) hp.pos
  have hf_inj : Set.InjOn f (B : Set (ZMod N)) := by
    apply Finset.injOn_of_card_image_eq
    rw [himg, Finset.card_image_of_injOn, Finset.card_range, hB_card]
    intro j₁ _ j₂ _ heq
    exact Nat.eq_of_mul_eq_mul_left hsp_pos heq
  have hf_form : ∀ a ∈ B, ∃ j < p, f a = (s / p) * j := by
    intro a ha
    have hm : f a ∈ (Finset.range p).image (fun j => (s / p) * j) := by
      rw [← himg]; exact Finset.mem_image_of_mem f ha
    rcases Finset.mem_image.mp hm with ⟨j, hj, hfj⟩
    exact ⟨j, Finset.mem_range.mp hj, hfj.symm⟩
  -- Factor `s / p = p ^ (ep - 1) * u` with `¬ (p ∣ u)`
  have hpep_s : p ^ ep ∣ s := Nat.ordProj_dvd s p
  let u := s / p ^ ep
  have hs_eq : p ^ ep * u = s := Nat.mul_div_cancel' hpep_s
  have hnot_pu : ¬ (p ∣ u) := not_prime_dvd_div_pow_factorization hs_pos.ne' hp
  have hsp_eq : s / p = p ^ (ep - 1) * u := by
    have h1 : (p ^ (ep - 1) * u) * p = s := by
      calc (p ^ (ep - 1) * u) * p = (p ^ (ep - 1) * p) * u := by ring
        _ = p ^ ep * u := by
            have he1 : (ep - 1) + 1 = ep := by omega
            rw [← pow_succ, he1]
        _ = s := hs_eq
    rw [← h1, Nat.mul_div_cancel _ hp.pos]
  refine ⟨hep_ge1, ?_, ?_, ?_⟩
  · -- Agree mod `p ^ (ep - 1)`
    intro a ha a' ha'
    have hm_pos : 0 < p ^ (ep - 1) := pow_pos hp.pos _
    have hm_s : p ^ (ep - 1) ∣ s := dvd_trans (Nat.pow_dvd_pow p (by omega)) hpep_s
    rw [mod_shift_eq_iff_int_dvd hm_pos hm_s hr_lt]
    obtain ⟨j, -, hfa⟩ := hf_form a ha
    obtain ⟨j', -, hfa'⟩ := hf_form a' ha'
    change (p ^ (ep - 1) : ℤ) ∣ ((f a : ℤ) - (f a' : ℤ))
    rw [hfa, hfa', hsp_eq]
    refine ⟨(u : ℤ) * ((j : ℤ) - (j' : ℤ)), ?_⟩
    push_cast; ring
  · -- Distinct points disagree mod `p ^ ep`
    intro a ha a' ha' hne heq_mod
    have hm_pos : 0 < p ^ ep := pow_pos hp.pos _
    rw [mod_shift_eq_iff_int_dvd hm_pos hpep_s hr_lt] at heq_mod
    change (p ^ ep : ℤ) ∣ ((f a : ℤ) - (f a' : ℤ)) at heq_mod
    obtain ⟨j, hj_lt, hfa⟩ := hf_form a ha
    obtain ⟨j', hj'_lt, hfa'⟩ := hf_form a' ha'
    have hpow_split : (p ^ ep : ℤ) = (p ^ (ep - 1) : ℤ) * (p : ℤ) := by
      have he1 : ep = (ep - 1) + 1 := by omega
      conv_lhs => rw [he1, pow_succ]
    have hdiff_eq : ((f a : ℤ) - (f a' : ℤ)) =
        (p ^ (ep - 1) : ℤ) * ((u : ℤ) * ((j : ℤ) - (j' : ℤ))) := by
      rw [hfa, hfa', hsp_eq]; push_cast; ring
    rw [hpow_split, hdiff_eq] at heq_mod
    have hpow_ne0 : (p ^ (ep - 1) : ℤ) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
    have hp_dvd_prod : (p : ℤ) ∣ (u : ℤ) * ((j : ℤ) - (j' : ℤ)) :=
      (mul_dvd_mul_iff_left hpow_ne0).mp heq_mod
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hp_int.dvd_or_dvd hp_dvd_prod with hp_u | hp_jj
    · exact hnot_pu (Int.ofNat_dvd.mp hp_u)
    · rcases hp_jj with ⟨k, hk⟩
      have hk0 : k = 0 := by
        by_contra hkne
        have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hkne
        have h2 : |(j : ℤ) - (j' : ℤ)| = (p : ℤ) * |k| := by
          rw [hk, abs_mul, abs_of_nonneg (Nat.cast_nonneg p)]
        have h3 : |(j : ℤ) - (j' : ℤ)| < (p : ℤ) := by rw [abs_lt]; omega
        nlinarith
      rw [hk0, mul_zero] at hk
      have hjeq : j = j' := by omega
      exact hne (hf_inj ha ha' (by rw [hfa, hfa', hjeq]))
  · -- Agree mod `q ^ (s.factorization q)` for any prime `q ≠ p`
    intro q hq hqp a ha a' ha'
    let eq := s.factorization q
    have hm_pos : 0 < q ^ eq := pow_pos hq.pos _
    have hqeq_s : q ^ eq ∣ s := Nat.ordProj_dvd s q
    have hqeq_sp : q ^ eq ∣ (s / p) := by
      have h1 : q ^ eq ∣ (s / p) * p := by rw [Nat.div_mul_cancel hp_s]; exact hqeq_s
      have hcop : Nat.Coprime (q ^ eq) p :=
        (hq.coprime_iff_not_dvd.mpr (fun h => hqp ((hp.dvd_iff_eq hq.ne_one).mp h).symm)).pow_left eq
      exact hcop.dvd_of_dvd_mul_right h1
    rw [mod_shift_eq_iff_int_dvd hm_pos hqeq_s hr_lt]
    change (q ^ eq : ℤ) ∣ ((f a : ℤ) - (f a' : ℤ))
    obtain ⟨j, -, hfa⟩ := hf_form a ha
    obtain ⟨j', -, hfa'⟩ := hf_form a' ha'
    rcases hqeq_sp with ⟨k, hk⟩
    rw [hfa, hfa', hk]
    refine ⟨(k : ℤ) * ((j : ℤ) - (j' : ℤ)), ?_⟩
    push_cast; ring

/-- **Lemma 4.2 Part 2 (Modular Form & Class-Size Bijection for `μ_{30}` Templates)**:
If `IsTemplate30Block T s ZMod.val A` and `p ∈ {2, 3, 5}`, let `ep = s.factorization p`.
Then `1 ≤ ep`, all points of `A` agree mod `p ^ (ep - 1)`, and there is a bijection `τ : A → T`
(`∀ a ∈ A, τ a ∈ T`) such that for all `a, a' ∈ A`,
`a.val % p ^ ep = a'.val % p ^ ep ↔ τ a % p = τ a' % p`, and every residue class
`A.filter (fun a => a.val % p ^ ep = a₀.val % p ^ ep)` (`a₀ ∈ A`) has the same cardinality as
`T.filter (fun t => t % p = τ a₀ % p)`. -/
lemma template30_block_prime_pow_congruences {N s p : ℕ} {T : Finset ℕ} {A : Finset (ZMod N)}
    (hA : IsTemplate30Block T s ZMod.val A)
    (hp_mem : p ∈ ({2, 3, 5} : Finset ℕ)) :
    let ep := s.factorization p
    1 ≤ ep ∧
    (∀ a ∈ A, ∀ a' ∈ A, a.val % p ^ (ep - 1) = a'.val % p ^ (ep - 1)) ∧
    ∃ τ : ZMod N → ℕ,
      Set.BijOn τ (A : Set (ZMod N)) (T : Set ℕ) ∧
      (∀ a ∈ A, ∀ a' ∈ A, (a.val % p ^ ep = a'.val % p ^ ep ↔ τ a % p = τ a' % p)) ∧
      (∀ a₀ ∈ A,
        (A.filter (fun a => a.val % p ^ ep = a₀.val % p ^ ep)).card =
        (T.filter (fun t => t % p = τ a₀ % p)).card) := by
  obtain ⟨h30_s, hA_card, r, hr_lt, himg⟩ := hA
  have hp : p.Prime := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp_mem
    rcases hp_mem with rfl | rfl | rfl <;> decide
  have hp_30 : p ∣ 30 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp_mem
    rcases hp_mem with rfl | rfl | rfl <;> decide
  have hnot_p2_30 : ¬ (p ^ 2 ∣ 30) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp_mem
    rcases hp_mem with rfl | rfl | rfl <;> decide
  have hs_pos : 0 < s := by
    rcases h30_s with ⟨k, hk⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp at hk; subst hk; omega
    · omega
  have hp_s : p ∣ s := dvd_trans hp_30 h30_s
  let ep := s.factorization p
  have hep_ge1 : 1 ≤ ep :=
    (hp.pow_dvd_iff_le_factorization hs_pos.ne').mp (by simpa using hp_s)
  have hpep_s : p ^ ep ∣ s := Nat.ordProj_dvd s p
  let g := s / 30
  have hg_pos : 0 < g := Nat.div_pos (Nat.le_of_dvd hs_pos h30_s) (by decide)
  have h30g : 30 * g = s := Nat.mul_div_cancel' h30_s
  -- Show `g = p ^ (ep - 1) * u` with `¬ (p ∣ u)`!
  have hval30 : (30 : ℕ).factorization p = 1 := by
    have hge1 : 1 ≤ (30 : ℕ).factorization p :=
      (hp.pow_dvd_iff_le_factorization (by decide)).mp (by simpa using hp_30)
    have hlt2 : ¬ (2 ≤ (30 : ℕ).factorization p) := fun h2 =>
      hnot_p2_30 (dvd_trans (Nat.pow_dvd_pow p h2) (Nat.ordProj_dvd 30 p))
    omega
  have hvalg : g.factorization p = ep - 1 := by
    have hfac_mul := Nat.factorization_mul (by decide : 30 ≠ 0) hg_pos.ne'
    have h1 := congrArg (fun F => F p) hfac_mul
    dsimp at h1
    rw [h30g, hval30] at h1
    dsimp [ep]; omega
  have hpep1_g : p ^ (ep - 1) ∣ g := by
    rw [← hvalg]; exact Nat.ordProj_dvd g p
  let u := g / p ^ (ep - 1)
  have hg_eq : p ^ (ep - 1) * u = g := Nat.mul_div_cancel' hpep1_g
  have hnot_pu : ¬ (p ∣ u) := by
    dsimp [u]
    rw [← hvalg]
    exact not_prime_dvd_div_pow_factorization hg_pos.ne' hp
  -- Construct `τ a := f a / g`!
  let f : ZMod N → ℕ := fun a => (a.val % s + s - r) % s
  let τ : ZMod N → ℕ := fun a => f a / g
  have hf_eq_gτ : ∀ a ∈ A, f a = g * τ a ∧ τ a ∈ T := by
    intro a ha
    have hm : f a ∈ T.image (fun t => g * t) := by
      dsimp [g]; rw [← himg]; exact Finset.mem_image_of_mem f ha
    rcases Finset.mem_image.mp hm with ⟨t, htT, hft⟩
    have hτ_eq : τ a = t := by
      dsimp [τ]; rw [← hft, Nat.mul_div_cancel_left t hg_pos]
    exact ⟨by rw [hτ_eq, hft], hτ_eq ▸ htT⟩
  have hτ_maps : Set.MapsTo τ (A : Set (ZMod N)) (T : Set ℕ) :=
    fun a ha => (hf_eq_gτ a ha).2
  have hf_inj : Set.InjOn f (A : Set (ZMod N)) := by
    apply Finset.injOn_of_card_image_eq
    rw [himg, Finset.card_image_of_injOn, hA_card]
    intro t₁ _ t₂ _ heq
    exact Nat.eq_of_mul_eq_mul_left hg_pos heq
  have hτ_inj : Set.InjOn τ (A : Set (ZMod N)) := by
    intro a₁ ha₁ a₂ ha₂ heq
    apply hf_inj ha₁ ha₂
    rw [(hf_eq_gτ a₁ ha₁).1, (hf_eq_gτ a₂ ha₂).1, heq]
  have hτ_surj : Set.SurjOn τ (A : Set (ZMod N)) (T : Set ℕ) := by
    intro t ht
    have hgt : g * t ∈ A.image f := by
      rw [himg]; exact Finset.mem_image_of_mem (fun x => g * x) ht
    rcases Finset.mem_image.mp hgt with ⟨a, haA, hfa⟩
    refine ⟨a, haA, ?_⟩
    dsimp [τ]; rw [hfa, Nat.mul_div_cancel_left t hg_pos]
  have hmod_iff : ∀ a ∈ A, ∀ a' ∈ A,
      (a.val % p ^ ep = a'.val % p ^ ep ↔ τ a % p = τ a' % p) := by
    intro a ha a' ha'
    rw [mod_shift_eq_iff_int_dvd (pow_pos hp.pos _) hpep_s hr_lt]
    change (p ^ ep : ℤ) ∣ ((f a : ℤ) - (f a' : ℤ)) ↔ _
    rw [(hf_eq_gτ a ha).1, (hf_eq_gτ a' ha').1, ← hg_eq]
    have hpow_split : (p ^ ep : ℤ) = (p ^ (ep - 1) : ℤ) * (p : ℤ) := by
      have he1 : ep = (ep - 1) + 1 := by omega
      conv_lhs => rw [he1, pow_succ]
    have hrhs_eq : ((p ^ (ep - 1) * u * τ a : ℕ) : ℤ) - ((p ^ (ep - 1) * u * τ a' : ℕ) : ℤ) =
        (p ^ (ep - 1) : ℤ) * ((u : ℤ) * ((τ a : ℤ) - (τ a' : ℤ))) := by
      push_cast; ring
    rw [hpow_split, hrhs_eq,
        mul_dvd_mul_iff_left (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero))]
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have : NeZero p := ⟨hp.ne_zero⟩
    rw [← zmod_natCast_eq_iff_mod_eq (m := p)]
    constructor
    · intro hdvd
      rcases hp_int.dvd_or_dvd hdvd with hp_u | hp_tt
      · exact False.elim (hnot_pu (Int.ofNat_dvd.mp hp_u))
      · have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd ((τ a : ℤ) - (τ a' : ℤ)) p).mpr hp_tt
        push_cast at hz
        exact sub_eq_zero.mp hz
    · intro hzeq
      refine dvd_mul_of_dvd_right ?_ _
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd ((τ a : ℤ) - (τ a' : ℤ)) p).mp
      push_cast
      exact sub_eq_zero.mpr hzeq
  refine ⟨hep_ge1, ?_, τ, ⟨hτ_maps, hτ_inj, hτ_surj⟩, hmod_iff, ?_⟩
  · -- All points agree mod `p ^ (ep - 1)`
    intro a ha a' ha'
    have hm_s : p ^ (ep - 1) ∣ s := dvd_trans (Nat.pow_dvd_pow p (by omega)) hpep_s
    rw [mod_shift_eq_iff_int_dvd (pow_pos hp.pos _) hm_s hr_lt]
    change (p ^ (ep - 1) : ℤ) ∣ ((f a : ℤ) - (f a' : ℤ))
    rw [(hf_eq_gτ a ha).1, (hf_eq_gτ a' ha').1, ← hg_eq]
    refine ⟨(u : ℤ) * ((τ a : ℤ) - (τ a' : ℤ)), ?_⟩
    push_cast; ring
  · -- Class cardinality equality via `Finset.card_bij`
    intro a₀ ha₀
    refine Finset.card_bij (fun a _ => τ a) ?_ ?_ ?_
    · intro a ha_f
      rcases Finset.mem_filter.mp ha_f with ⟨haA, hmod⟩
      exact Finset.mem_filter.mpr ⟨hτ_maps haA, (hmod_iff a haA a₀ ha₀).mp hmod⟩
    · intro a₁ ha₁ a₂ ha₂ heq
      exact hτ_inj (Finset.mem_filter.mp ha₁).1 (Finset.mem_filter.mp ha₂).1 heq
    · intro t ht_f
      rcases Finset.mem_filter.mp ht_f with ⟨htT, hmod_t⟩
      rcases hτ_surj htT with ⟨a, haA, hτa⟩
      refine ⟨a, Finset.mem_filter.mpr ⟨haA, ?_⟩, hτa⟩
      exact (hmod_iff a haA a₀ ha₀).mpr (by rwa [hτa])

/-- **Uniqueness of `v_2, v_3, v_5` Across `μ_{30}`-Template Divisors**:
Any two `s₁, s₂` realizing templates `T₁, T₂ ∈ {R_{5:3}, Z_1, Z_2}` on `A` share the same
`2`-, `3`-, and `5`-adic valuations. -/
lemma template30_unique_factorization {N s₁ s₂ p : ℕ} {T₁ T₂ : Finset ℕ} {A : Finset (ZMod N)}
    (h₁ : IsTemplate30Block T₁ s₁ ZMod.val A) (h₂ : IsTemplate30Block T₂ s₂ ZMod.val A)
    (hT₁ : T₁ = templateR53 ∨ T₁ = templateZ1 ∨ T₁ = templateZ2)
    (hT₂ : T₂ = templateR53 ∨ T₂ = templateZ1 ∨ T₂ = templateZ2)
    (hp_mem : p ∈ ({2, 3, 5} : Finset ℕ)) :
    s₁.factorization p = s₂.factorization p := by
  obtain ⟨he₁, hall₁, τ₁, hbij₁, hiff₁, _⟩ := template30_block_prime_pow_congruences h₁ hp_mem
  obtain ⟨he₂, hall₂, τ₂, hbij₂, hiff₂, _⟩ := template30_block_prime_pow_congruences h₂ hp_mem
  have hex_consec : ∀ (T : Finset ℕ),
      (T = templateR53 ∨ T = templateZ1 ∨ T = templateZ2) →
      ∃ t₀ ∈ T, (t₀ + 1) ∈ T := by
    rintro T (rfl | rfl | rfl)
    · exact ⟨5, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
  have hconsec_mod_ne : ∀ t₀ : ℕ, t₀ % p ≠ (t₀ + 1) % p := by
    intro t₀
    have hp_cases : p = 2 ∨ p = 3 ∨ p = 5 := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hp_mem
    rcases hp_cases with rfl | rfl | rfl <;> omega
  have hnot_lt12 : ¬ (s₁.factorization p < s₂.factorization p) := by
    intro hlt
    obtain ⟨t₀, ht₀, ht₁⟩ := hex_consec T₁ hT₁
    rcases hbij₁.2.2 ht₀ with ⟨a, haA, hτa⟩
    rcases hbij₁.2.2 ht₁ with ⟨b, hbA, hτb⟩
    have hab_eq : a.val % p ^ (s₁.factorization p) = b.val % p ^ (s₁.factorization p) :=
      mod_pow_eq_of_le (by omega : s₁.factorization p ≤ s₂.factorization p - 1) (hall₂ a haA b hbA)
    have hmod_p := (hiff₁ a haA b hbA).mp hab_eq
    rw [hτa, hτb] at hmod_p
    exact hconsec_mod_ne t₀ hmod_p
  have hnot_lt21 : ¬ (s₂.factorization p < s₁.factorization p) := by
    intro hlt
    obtain ⟨t₀, ht₀, ht₁⟩ := hex_consec T₂ hT₂
    rcases hbij₂.2.2 ht₀ with ⟨a, haA, hτa⟩
    rcases hbij₂.2.2 ht₁ with ⟨b, hbA, hτb⟩
    have hab_eq : a.val % p ^ (s₂.factorization p) = b.val % p ^ (s₂.factorization p) :=
      mod_pow_eq_of_le (by omega : s₂.factorization p ≤ s₁.factorization p - 1) (hall₁ a haA b hbA)
    have hmod_p := (hiff₂ a haA b hbA).mp hab_eq
    rw [hτa, hτb] at hmod_p
    exact hconsec_mod_ne t₀ hmod_p
  omega

/-- **Claim B (Section 5, `k = 6`)**:
If `IsTemplate30Block templateR53 s ZMod.val A`, then `2 ^ (s.factorization 2) ∉ S_N(A)`. -/
lemma pow_2_not_mem_cyclotomicDivisors_of_templateR53 {N s : ℕ} {A : Finset (ZMod N)}
    (hA : IsTemplate30Block templateR53 s ZMod.val A) :
    2 ^ (s.factorization 2) ∉ cyclotomicDivisors N A := by
  intro hmem_S
  have hA6 : A.card = 6 := hA.2.1.trans (by decide : templateR53.card = 6)
  obtain ⟨he₂, -, τ, hbij, -, hcard_cls⟩ :=
    template30_block_prime_pow_congruences hA (by simp : 2 ∈ ({2, 3, 5} : Finset ℕ))
  let e₂ := s.factorization 2
  rcases hbij.2.2 (by decide : 6 ∈ templateR53) with ⟨a₆, ha₆A, hτ₆⟩
  have hcls4 : (A.filter (fun a => a.val % 2 ^ e₂ = a₆.val % 2 ^ e₂)).card = 4 := by
    rw [hcard_cls a₆ ha₆A, hτ₆]
    decide
  have hcyc : cyclotomic (2 ^ e₂) ℤ ∣ maskPoly A := (Finset.mem_filter.mp hmem_S).2.2
  have hf4 := (cyclotomic_prime_pow_dvd_iff_equidistributed A ZMod.val (by decide : Nat.Prime 2) he₂).mp hcyc
  let c := a₆.val % 2 ^ e₂
  let r₀ := c % 2 ^ (e₂ - 1)
  let q₀ := c / 2 ^ (e₂ - 1)
  have hc_lt : c < 2 * 2 ^ (e₂ - 1) := by
    have hpow : 2 ^ e₂ = 2 * 2 ^ (e₂ - 1) := by
      have : e₂ = (e₂ - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    rw [← hpow]
    exact Nat.mod_lt _ (pow_pos (by decide) e₂)
  have hr₀_lt : r₀ < 2 ^ (e₂ - 1) := Nat.mod_lt _ (pow_pos (by decide) _)
  have hq₀_lt : q₀ < 2 := (Nat.div_lt_iff_lt_mul (pow_pos (by decide) _)).mpr hc_lt
  have hc_eq : c = r₀ + q₀ * 2 ^ (e₂ - 1) := by
    dsimp [r₀, q₀]; rw [mul_comm, add_comm]; exact (Nat.div_add_mod c _).symm
  let F0 := A.filter (fun a => a.val % 2 ^ e₂ = r₀ + 0 * 2 ^ (e₂ - 1))
  let F1 := A.filter (fun a => a.val % 2 ^ e₂ = r₀ + 1 * 2 ^ (e₂ - 1))
  have hF0_4 : F0.card = 4 := by
    have h := hf4 r₀ hr₀_lt 0 (by decide) q₀ hq₀_lt
    rwa [← hc_eq, hcls4] at h
  have hF1_4 : F1.card = 4 := by
    have h := hf4 r₀ hr₀_lt 1 (by decide) q₀ hq₀_lt
    rwa [← hc_eq, hcls4] at h
  have hdisj : Disjoint F0 F1 := by
    rw [Finset.disjoint_left]
    intro a h0 h1
    have eq0 := (Finset.mem_filter.mp h0).2
    have eq1 := (Finset.mem_filter.mp h1).2
    have : 0 < 2 ^ (e₂ - 1) := pow_pos (by decide) _
    omega
  have hunion_sub : F0 ∪ F1 ⊆ A :=
    Finset.union_subset (Finset.filter_subset _ A) (Finset.filter_subset _ A)
  have hle6 := Finset.card_le_card hunion_sub
  rw [Finset.card_union_of_disjoint hdisj, hF0_4, hF1_4, hA6] at hle6
  omega

/-- **Claim A (Section 5, `k = 6`)**:
If `IsTemplate30Block templateR53 s ZMod.val A`, then `3 ^ j ∉ S_N(A)` for EVERY `j : ℕ`. -/
lemma pow_3_not_mem_cyclotomicDivisors_of_templateR53 {N s j : ℕ} {A : Finset (ZMod N)}
    (hA : IsTemplate30Block templateR53 s ZMod.val A) :
    3 ^ j ∉ cyclotomicDivisors N A := by
  intro hmem_S
  have hj_ge1 : 1 ≤ j := by
    have hgt1 : 1 < 3 ^ j := (Finset.mem_filter.mp hmem_S).2.1
    by_contra hj0
    have : j = 0 := by omega
    rw [this, pow_zero] at hgt1; omega
  have hA6 : A.card = 6 := hA.2.1.trans (by decide : templateR53.card = 6)
  obtain ⟨he₃, hall₃, τ, hbij, -, hcard_cls⟩ :=
    template30_block_prime_pow_congruences hA (by simp : 3 ∈ ({2, 3, 5} : Finset ℕ))
  let e₃ := s.factorization 3
  rcases hbij.2.2 (by decide : 5 ∈ templateR53) with ⟨a₅, ha₅A, hτ₅⟩
  have hcls1 : (A.filter (fun a => a.val % 3 ^ e₃ = a₅.val % 3 ^ e₃)).card = 1 := by
    rw [hcard_cls a₅ ha₅A, hτ₅]
    decide
  have hcyc : cyclotomic (3 ^ j) ℤ ∣ maskPoly A := (Finset.mem_filter.mp hmem_S).2.2
  have hf4 := (cyclotomic_prime_pow_dvd_iff_equidistributed A ZMod.val (by decide : Nat.Prime 3) hj_ge1).mp hcyc
  -- Notice: for ANY `c < 3 ^ (j - 1)`, `A.filter (fun a => a.val % 3 ^ (j - 1) = c)` splits into
  -- 3 equal-sized mod-`3 ^ j` classes by (F4), so `3` divides its cardinality AND each sub-class card ≤ 2!
  have hf4_three_sub : ∀ r < 3 ^ (j - 1),
      (A.filter (fun a => a.val % 3 ^ (j - 1) = r)).card =
        3 * (A.filter (fun a => a.val % 3 ^ j = r + 0 * 3 ^ (j - 1))).card := by
    intro r hr
    let G (q : ℕ) := A.filter (fun a => a.val % 3 ^ j = r + q * 3 ^ (j - 1))
    have hdisjG : (Finset.range 3 : Set ℕ).PairwiseDisjoint G := by
      intro q₁ _ q₂ _ hne
      change Disjoint (G q₁) (G q₂)
      rw [Finset.disjoint_left]
      intro a h1 h2
      have eq1 := (Finset.mem_filter.mp h1).2
      have eq2 := (Finset.mem_filter.mp h2).2
      have hmul_eq : q₁ * 3 ^ (j - 1) = q₂ * 3 ^ (j - 1) := by omega
      exact hne (Nat.eq_of_mul_eq_mul_right (pow_pos (by decide) _) hmul_eq)
    have hunionG : (Finset.range 3).biUnion G =
        A.filter (fun a => a.val % 3 ^ (j - 1) = r) := by
      ext a
      simp only [Finset.mem_biUnion, Finset.mem_range, G, Finset.mem_filter]
      have hpow_j : 3 ^ j = 3 * 3 ^ (j - 1) := by
        have : j = (j - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
      constructor
      · rintro ⟨q, -, haA, hmod_j⟩
        refine ⟨haA, ?_⟩
        have hdvd : 3 ^ (j - 1) ∣ 3 ^ j := Nat.pow_dvd_pow 3 (by omega)
        rw [← Nat.mod_mod_of_dvd a.val hdvd, hmod_j, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt hr]
      · rintro ⟨haA, hmod_j1⟩
        let c := a.val % 3 ^ j
        have hc_mod : c % 3 ^ (j - 1) = r := by
          dsimp [c]
          rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 (by omega)), hmod_j1]
        let q := c / 3 ^ (j - 1)
        have hq_lt : q < 3 := by
          dsimp [q, c]
          refine (Nat.div_lt_iff_lt_mul (pow_pos (by decide) _)).mpr ?_
          rw [← hpow_j]
          exact Nat.mod_lt _ (pow_pos (by decide) j)
        refine ⟨q, hq_lt, haA, ?_⟩
        dsimp [q]
        change c = r + (c / 3 ^ (j - 1)) * 3 ^ (j - 1)
        rw [← hc_mod, mul_comm, add_comm, Nat.div_add_mod]
    rw [← hunionG, Finset.card_biUnion hdisjG]
    have hcongr : ∀ q ∈ Finset.range 3, (G q).card = (G 0).card :=
      fun q hq => hf4 r hr q (Finset.mem_range.mp hq) 0 (by decide)
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul]
  -- Now compare `j` with `e₃`!
  by_cases hj_le : j ≤ e₃ - 1
  · -- All 6 elements of `A` agree with `a₅` mod `3 ^ j` (hence mod `3 ^ (j - 1)` AND mod `3 ^ j`!)
    let c := a₅.val % 3 ^ j
    let r := c % 3 ^ (j - 1)
    let q := c / 3 ^ (j - 1)
    have hr_lt : r < 3 ^ (j - 1) := Nat.mod_lt _ (pow_pos (by decide) _)
    have hq_lt : q < 3 := by
      dsimp [q, c]
      refine (Nat.div_lt_iff_lt_mul (pow_pos (by decide) _)).mpr ?_
      have : 3 * 3 ^ (j - 1) = 3 ^ j := by
        have hj1 : (j - 1) + 1 = j := by omega
        rw [← pow_succ', hj1]
      rw [this]
      exact Nat.mod_lt _ (pow_pos (by decide) j)
    have hc_eq : c = r + q * 3 ^ (j - 1) := by
      dsimp [r, q]; rw [mul_comm, add_comm]; exact (Nat.div_add_mod c _).symm
    have hall_c : A.filter (fun a => a.val % 3 ^ j = c) = A := by
      rw [Finset.filter_eq_self]
      intro a ha
      exact mod_pow_eq_of_le hj_le (hall₃ a ha a₅ ha₅A)
    have hq_card6 : (A.filter (fun a => a.val % 3 ^ j = r + q * 3 ^ (j - 1))).card = 6 := by
      rw [← hc_eq, hall_c, hA6]
    have h0_card6 : (A.filter (fun a => a.val % 3 ^ j = r + 0 * 3 ^ (j - 1))).card = 6 := by
      rw [← hq_card6]
      exact hf4 r hr_lt 0 (by decide) q hq_lt
    have hsub_le : (A.filter (fun a => a.val % 3 ^ (j - 1) = r)).card ≤ 6 :=
      (Finset.card_le_card (Finset.filter_subset _ A)).trans_eq hA6
    rw [hf4_three_sub r hr_lt, h0_card6] at hsub_le
    omega
  · -- `e₃ ≤ j`, so `e₃ ≤ j` splits into `j = e₃` vs `e₃ ≤ j - 1`!
    by_cases hj_eq : j = e₃
    · subst hj_eq
      let r := a₅.val % 3 ^ (e₃ - 1)
      have hr_lt : r < 3 ^ (e₃ - 1) := Nat.mod_lt _ (pow_pos (by decide) _)
      have hall_r : A.filter (fun a => a.val % 3 ^ (e₃ - 1) = r) = A := by
        rw [Finset.filter_eq_self]
        intro a ha
        exact hall₃ a ha a₅ ha₅A
      let c := a₅.val % 3 ^ e₃
      let q := c / 3 ^ (e₃ - 1)
      have hq_lt : q < 3 := by
        dsimp [q, c]
        refine (Nat.div_lt_iff_lt_mul (pow_pos (by decide) _)).mpr ?_
        have : 3 * 3 ^ (e₃ - 1) = 3 ^ e₃ := by
          have hj1 : (e₃ - 1) + 1 = e₃ := by omega
          rw [← pow_succ', hj1]
        rw [this]; exact Nat.mod_lt _ (pow_pos (by decide) e₃)
      have hc_eq : c = r + q * 3 ^ (e₃ - 1) := by
        have hc_mod : c % 3 ^ (e₃ - 1) = r := by
          dsimp [c, r]; exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 (by omega))
        rw [← hc_mod]; dsimp [q]; rw [mul_comm, add_comm]; exact (Nat.div_add_mod c _).symm
      have h0_card1 : (A.filter (fun a => a.val % 3 ^ e₃ = r + 0 * 3 ^ (e₃ - 1))).card = 1 := by
        rw [hf4 r hr_lt 0 (by decide) q hq_lt, ← hc_eq]
        exact hcls1
      have h6_eq3 := hf4_three_sub r hr_lt
      rw [hall_r, hA6, h0_card1] at h6_eq3
      omega
    · -- `e₃ ≤ j - 1`: singleton class `{a₅}` mod `3 ^ e₃` forces mod `3 ^ (j - 1)` class of `a₅` to have card 1!
      have he3_le : e₃ ≤ j - 1 := by omega
      let r := a₅.val % 3 ^ (j - 1)
      have hr_lt : r < 3 ^ (j - 1) := Nat.mod_lt _ (pow_pos (by decide) _)
      have hsub_cls : A.filter (fun a => a.val % 3 ^ (j - 1) = r) ⊆
          A.filter (fun a => a.val % 3 ^ e₃ = a₅.val % 3 ^ e₃) := by
        intro a ha
        rcases Finset.mem_filter.mp ha with ⟨haA, hmod⟩
        exact Finset.mem_filter.mpr ⟨haA, mod_pow_eq_of_le he3_le hmod⟩
      have hge1 : 1 ≤ (A.filter (fun a => a.val % 3 ^ (j - 1) = r)).card :=
        Finset.card_pos.mpr ⟨a₅, Finset.mem_filter.mpr ⟨ha₅A, rfl⟩⟩
      have hle1 : (A.filter (fun a => a.val % 3 ^ (j - 1) = r)).card ≤ 1 :=
        (Finset.card_le_card hsub_cls).trans_eq hcls1
      have hcard1 : (A.filter (fun a => a.val % 3 ^ (j - 1) = r)).card = 1 := by omega
      have hdiv3 := hf4_three_sub r hr_lt
      rw [hcard1] at hdiv3
      omega

/-- **Mod-`2 ^ e₂` Class Bound for Type `ζ` (`Z_1` or `Z_2`)**:
Every residue class of `A` modulo `2 ^ (s.factorization 2)` has cardinality at most `4`. -/
lemma templateZ_class_mod2_le_4 {N s : ℕ} {T : Finset ℕ} {A : Finset (ZMod N)}
    (hT : T = templateZ1 ∨ T = templateZ2)
    (hA : IsTemplate30Block T s ZMod.val A) (c : ℕ) :
    (A.filter (fun a => a.val % 2 ^ (s.factorization 2) = c)).card ≤ 4 := by
  by_cases hne : (A.filter (fun a => a.val % 2 ^ (s.factorization 2) = c)).Nonempty
  · rcases hne with ⟨a₀, ha₀_f⟩
    rcases Finset.mem_filter.mp ha₀_f with ⟨ha₀A, hmod₀⟩
    rw [← hmod₀]
    obtain ⟨-, -, τ, hbij, -, hcard_cls⟩ :=
      template30_block_prime_pow_congruences hA (by simp : 2 ∈ ({2, 3, 5} : Finset ℕ))
    rw [hcard_cls a₀ ha₀A]
    have ht₀ : τ a₀ ∈ T := hbij.1 ha₀A
    rcases hT with rfl | rfl
    · have hchk : ∀ t₀ ∈ templateZ1, (templateZ1.filter (fun t => t % 2 = t₀ % 2)).card ≤ 4 := by decide
      exact hchk (τ a₀) ht₀
    · have hchk : ∀ t₀ ∈ templateZ2, (templateZ2.filter (fun t => t % 2 = t₀ % 2)).card ≤ 4 := by decide
      exact hchk (τ a₀) ht₀
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    omega

end TruthMines.Results.WeakTilingSmallIntegerSets
