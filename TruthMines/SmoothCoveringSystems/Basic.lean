import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Congruence Systems, Periodic Covered Density, and Coprime Bonferroni Bounds

This module develops the foundational arithmetic and combinatorial framework for finite
congruence systems `S = {x ≡ r_i (mod m_i)}` over `ℤ`, including:

* Periodic covered and uncovered residue counts modulo any common multiple `L` of the moduli,
  together with period-invariance of the asymptotic covered density `coveredDensity S : ℚ`.
* Exact equivalence between covering all integers (`CoversAllInt S`) and achieving unit covered
  density (`coveredDensity S = 1`).
* Single-congruence density, the union bound `coveredDensity S ≤ reciprocalSum S`, and the
  Chinese Remainder Theorem multiplicative independence law
  `1 - coveredDensity (S₁ ∪ S₂) = (1 - coveredDensity S₁) * (1 - coveredDensity S₂)`
  for cross-coprime congruence systems.
* The three-term coprime inclusion-exclusion functional `coprimeBonferroniBound S` of
  Harrington, Klein, Lowrance, and Trifonov (`arXiv:2605.18644`, Theorem 1.9 and Open Problem 4),
  together with its exact convolution decomposition across cross-coprime unions.
-/

set_option autoImplicit false

namespace TruthMines.SmoothCoveringSystems

/-- A single congruence `x ≡ residue (mod modulus)` on `ℤ`. -/
structure Congruence where
  residue : ℤ
  modulus : ℕ
  deriving DecidableEq, Repr

/-- An integer `x` satisfies congruence `c` when `(c.modulus : ℤ) ∣ (x - c.residue)`. -/
def Congruence.Covers (c : Congruence) (x : ℤ) : Prop :=
  (c.modulus : ℤ) ∣ (x - c.residue)

instance (c : Congruence) (x : ℤ) : Decidable (c.Covers x) :=
  inferInstanceAs (Decidable ((c.modulus : ℤ) ∣ (x - c.residue)))

/-- A finite congruence system `S` covers `x : ℤ` if at least one `c ∈ S` covers `x`. -/
def SystemCovers (S : Finset Congruence) (x : ℤ) : Prop :=
  ∃ c ∈ S, c.Covers x

instance (S : Finset Congruence) (x : ℤ) : Decidable (SystemCovers S x) :=
  inferInstanceAs (Decidable (∃ c ∈ S, c.Covers x))

/-- `S` is a covering system of `ℤ` if every integer is covered by at least one congruence in `S`. -/
def CoversAllInt (S : Finset Congruence) : Prop :=
  ∀ x : ℤ, SystemCovers S x

/-- Every modulus in `S` is an integer `≥ 2`. -/
def ValidModuli (S : Finset Congruence) : Prop :=
  ∀ c ∈ S, 2 ≤ c.modulus

/-- `S` has distinct moduli if no two distinct congruences in `S` share the same modulus. -/
def IsDistinctModuli (S : Finset Congruence) : Prop :=
  ∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁.modulus = c₂.modulus → c₁ = c₂

/-- Every modulus in `S` is at least `m₀`. -/
def MinModulusGe (S : Finset Congruence) (m₀ : ℕ) : Prop :=
  ∀ c ∈ S, m₀ ≤ c.modulus

instance (S : Finset Congruence) : Decidable (ValidModuli S) :=
  inferInstanceAs (Decidable (∀ c ∈ S, 2 ≤ c.modulus))

instance (S : Finset Congruence) : Decidable (IsDistinctModuli S) :=
  inferInstanceAs (Decidable (∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁.modulus = c₂.modulus → c₁ = c₂))

instance (S : Finset Congruence) (m₀ : ℕ) : Decidable (MinModulusGe S m₀) :=
  inferInstanceAs (Decidable (∀ c ∈ S, m₀ ≤ c.modulus))

/-- Every modulus in `S` divides `L`. -/
def ModuliDivide (S : Finset Congruence) (L : ℕ) : Prop :=
  ∀ c ∈ S, c.modulus ∣ L

instance (S : Finset Congruence) (L : ℕ) : Decidable (ModuliDivide S L) :=
  inferInstanceAs (Decidable (∀ c ∈ S, c.modulus ∣ L))

/-- The least common multiple of all moduli in `S` (equals `1` when `S = ∅`). -/
def systemLcm (S : Finset Congruence) : ℕ :=
  S.lcm Congruence.modulus

@[simp]
theorem systemCovers_union (S₁ S₂ : Finset Congruence) (x : ℤ) :
    SystemCovers (S₁ ∪ S₂) x ↔ SystemCovers S₁ x ∨ SystemCovers S₂ x := by
  simp only [SystemCovers, Finset.mem_union]
  constructor
  · rintro ⟨c, hc | hc, hx⟩
    · exact Or.inl ⟨c, hc, hx⟩
    · exact Or.inr ⟨c, hc, hx⟩
  · rintro (⟨c, hc, hx⟩ | ⟨c, hc, hx⟩)
    · exact ⟨c, Or.inl hc, hx⟩
    · exact ⟨c, Or.inr hc, hx⟩

@[simp]
theorem systemCovers_empty (x : ℤ) : ¬ SystemCovers ∅ x := by
  rintro ⟨c, hc, _⟩
  exact Finset.notMem_empty c hc

@[simp]
theorem systemCovers_singleton (c : Congruence) (x : ℤ) :
    SystemCovers {c} x ↔ c.Covers x := by
  simp [SystemCovers]

theorem ValidModuli.union {S₁ S₂ : Finset Congruence}
    (h₁ : ValidModuli S₁) (h₂ : ValidModuli S₂) :
    ValidModuli (S₁ ∪ S₂) := by
  intro c hc
  rcases Finset.mem_union.mp hc with h | h
  · exact h₁ c h
  · exact h₂ c h

theorem ModuliDivide.of_dvd {S : Finset Congruence} {L₁ L₂ : ℕ}
    (h : ModuliDivide S L₁) (hdvd : L₁ ∣ L₂) : ModuliDivide S L₂ :=
  fun c hc => dvd_trans (h c hc) hdvd

theorem moduliDivide_systemLcm (S : Finset Congruence) :
    ModuliDivide S (systemLcm S) :=
  fun _ hc => Finset.dvd_lcm hc

theorem systemLcm_dvd_of_moduliDivide {S : Finset Congruence} {L : ℕ}
    (h : ModuliDivide S L) : systemLcm S ∣ L :=
  Finset.lcm_dvd h

theorem systemLcm_pos {S : Finset Congruence} (hS : ValidModuli S) :
    0 < systemLcm S := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [systemLcm]
  | @insert c T _ ih =>
    have hc : 2 ≤ c.modulus := hS c (Finset.mem_insert_self c T)
    have hT : ValidModuli T := fun x hx => hS x (Finset.mem_insert_of_mem hx)
    have hposT : 0 < systemLcm T := ih hT
    unfold systemLcm at hposT ⊢
    rw [Finset.lcm_insert]
    exact Nat.lcm_pos (by omega) hposT

theorem Congruence.covers_add_mul {c : Congruence} {L : ℕ}
    (hdvd : c.modulus ∣ L) (x q : ℤ) :
    c.Covers (x + (L : ℤ) * q) ↔ c.Covers x := by
  unfold Congruence.Covers
  rcases hdvd with ⟨k, rfl⟩
  have hshift : (x + ((c.modulus * k : ℕ) : ℤ) * q) - c.residue =
      (x - c.residue) + (c.modulus : ℤ) * ((k : ℤ) * q) := by
    push_cast
    ring
  rw [hshift]
  exact dvd_add_left (dvd_mul_right (c.modulus : ℤ) ((k : ℤ) * q))

theorem Congruence.covers_emod {c : Congruence} {L : ℕ}
    (hdvd : c.modulus ∣ L) (x : ℤ) :
    c.Covers (x % (L : ℤ)) ↔ c.Covers x := by
  have hdecomp : x = x % (L : ℤ) + (L : ℤ) * (x / (L : ℤ)) := (Int.emod_add_mul_ediv x (L : ℤ)).symm
  conv_rhs => rw [hdecomp]
  exact (c.covers_add_mul hdvd (x % (L : ℤ)) (x / (L : ℤ))).symm

theorem Congruence.covers_natMod {c : Congruence} {L : ℕ}
    (hdvd : c.modulus ∣ L) (x : ℕ) :
    c.Covers ((x % L : ℕ) : ℤ) ↔ c.Covers (x : ℤ) := by
  have hcast : ((x % L : ℕ) : ℤ) = (x : ℤ) % (L : ℤ) := Int.natCast_emod x L
  rw [hcast]
  exact c.covers_emod hdvd (x : ℤ)

theorem systemCovers_emod {S : Finset Congruence} {L : ℕ}
    (hL : ModuliDivide S L) (x : ℤ) :
    SystemCovers S (x % (L : ℤ)) ↔ SystemCovers S x := by
  simp only [SystemCovers]
  exact exists_congr (fun c => and_congr_right (fun hc => c.covers_emod (hL c hc) x))

theorem systemCovers_natMod {S : Finset Congruence} {L : ℕ}
    (hL : ModuliDivide S L) (x : ℕ) :
    SystemCovers S ((x % L : ℕ) : ℤ) ↔ SystemCovers S (x : ℤ) := by
  simp only [SystemCovers]
  exact exists_congr (fun c => and_congr_right (fun hc => c.covers_natMod (hL c hc) x))

/-- Residue classes in `{0, ..., L - 1}` covered by `S`. -/
def coveredSet (L : ℕ) (S : Finset Congruence) : Finset ℕ :=
  (Finset.range L).filter (fun x : ℕ => SystemCovers S (x : ℤ))

/-- Residue classes in `{0, ..., L - 1}` left uncovered by `S`. -/
def uncoveredSet (L : ℕ) (S : Finset Congruence) : Finset ℕ :=
  (Finset.range L).filter (fun x : ℕ => ¬ SystemCovers S (x : ℤ))

/-- Number of integers in `{0, ..., L - 1}` covered by `S`. -/
def coveredCount (L : ℕ) (S : Finset Congruence) : ℕ :=
  (coveredSet L S).card

/-- Number of integers in `{0, ..., L - 1}` left uncovered by `S`. -/
def uncoveredCount (L : ℕ) (S : Finset Congruence) : ℕ :=
  (uncoveredSet L S).card

theorem coveredCount_add_uncoveredCount (L : ℕ) (S : Finset Congruence) :
    coveredCount L S + uncoveredCount L S = L := by
  unfold coveredCount uncoveredCount coveredSet uncoveredSet
  have h := Finset.card_filter_add_card_filter_not
    (s := Finset.range L) (p := fun x : ℕ => SystemCovers S (x : ℤ))
  simpa using h

theorem coveredCount_le (L : ℕ) (S : Finset Congruence) :
    coveredCount L S ≤ L := by
  have h := coveredCount_add_uncoveredCount L S
  omega

/-- Asymptotic covered density of `S` on `ℤ`, evaluated over one fundamental LCM period. -/
def coveredDensity (S : Finset Congruence) : ℚ :=
  (coveredCount (systemLcm S) S : ℚ) / (systemLcm S : ℚ)

/-- Bijection `(q, r) ↦ L * q + r` between `range k ×ˢ range L` and `range (L * k)`. -/
theorem range_mul_eq_image (L k : ℕ) (hL : 0 < L) :
    (Finset.range k ×ˢ Finset.range L).image (fun p : ℕ × ℕ => L * p.1 + p.2) =
      Finset.range (L * k) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨q, r, ⟨hq, hr⟩, rfl⟩
    nlinarith
  · intro hx
    refine ⟨x / L, x % L, ⟨?_, Nat.mod_lt x hL⟩, Nat.div_add_mod x L⟩
    exact (Nat.div_lt_iff_lt_mul hL).mpr (by simpa [Nat.mul_comm] using hx)

theorem injOn_div_mod_pair (L k : ℕ) :
    Set.InjOn (fun p : ℕ × ℕ => L * p.1 + p.2)
      ((Finset.range k ×ˢ Finset.range L : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  rintro ⟨q₁, r₁⟩ h₁ ⟨q₂, r₂⟩ h₂ heq
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at h₁ h₂
  dsimp only at heq
  have hq : q₁ = q₂ := by nlinarith [h₁.2, h₂.2]
  subst hq
  exact Prod.ext rfl (by omega)

theorem coveredCount_mul {S : Finset Congruence} {L : ℕ}
    (hdiv : ModuliDivide S L) (hL : 0 < L) (k : ℕ) :
    coveredCount (L * k) S = k * coveredCount L S := by
  unfold coveredCount coveredSet
  have himg : ((Finset.range k ×ˢ ((Finset.range L).filter (fun r : ℕ => SystemCovers S (r : ℤ)))).image
      (fun p : ℕ × ℕ => L * p.1 + p.2)) =
      (Finset.range (L * k)).filter (fun x : ℕ => SystemCovers S (x : ℤ)) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Finset.mem_filter,
      Prod.exists]
    constructor
    · rintro ⟨q, r, ⟨hq, hr, hcov⟩, rfl⟩
      refine ⟨by nlinarith, ?_⟩
      have hmod : (L * q + r) % L = r := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      rw [← systemCovers_natMod hdiv (L * q + r), hmod]
      exact hcov
    · rintro ⟨hx, hcov⟩
      refine ⟨x / L, x % L, ⟨?_, ⟨Nat.mod_lt x hL, ?_⟩⟩, Nat.div_add_mod x L⟩
      · exact (Nat.div_lt_iff_lt_mul hL).mpr (by simpa [Nat.mul_comm] using hx)
      · exact (systemCovers_natMod hdiv x).mpr hcov
  rw [← himg]
  have hinj : Set.InjOn (fun p : ℕ × ℕ => L * p.1 + p.2)
      ((Finset.range k ×ˢ ((Finset.range L).filter (fun r : ℕ => SystemCovers S (r : ℤ))) :
        Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    refine (injOn_div_mod_pair L k).mono ?_
    intro p hp
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1⟩
  rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range]

theorem uncoveredCount_mul {S : Finset Congruence} {L : ℕ}
    (hdiv : ModuliDivide S L) (hL : 0 < L) (k : ℕ) :
    uncoveredCount (L * k) S = k * uncoveredCount L S := by
  have h₁ := coveredCount_add_uncoveredCount (L * k) S
  have h₂ := coveredCount_add_uncoveredCount L S
  have h₃ := coveredCount_mul hdiv hL k
  nlinarith

theorem coveredDensity_eq_of_moduliDivide {S : Finset Congruence} {L : ℕ}
    (hS : ValidModuli S) (hdiv : ModuliDivide S L) (hL : 0 < L) :
    (coveredCount L S : ℚ) / (L : ℚ) = coveredDensity S := by
  unfold coveredDensity
  have hMpos : 0 < systemLcm S := systemLcm_pos hS
  rcases systemLcm_dvd_of_moduliDivide hdiv with ⟨k, rfl⟩
  have hkpos : 0 < k := Nat.pos_of_mul_pos_left hL
  rw [coveredCount_mul (moduliDivide_systemLcm S) hMpos k]
  have hMq : (systemLcm S : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hkq : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp

theorem one_sub_coveredDensity_eq_of_moduliDivide {S : Finset Congruence} {L : ℕ}
    (hS : ValidModuli S) (hdiv : ModuliDivide S L) (hL : 0 < L) :
    1 - coveredDensity S = (uncoveredCount L S : ℚ) / (L : ℚ) := by
  rw [← coveredDensity_eq_of_moduliDivide hS hdiv hL]
  have hsum := coveredCount_add_uncoveredCount L S
  have hLq : (L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsumq : (coveredCount L S : ℚ) + (uncoveredCount L S : ℚ) = (L : ℚ) := by
    exact_mod_cast hsum
  field_simp
  linarith

theorem coveredDensity_nonneg (S : Finset Congruence) : 0 ≤ coveredDensity S := by
  unfold coveredDensity
  positivity

theorem coveredDensity_le_one {S : Finset Congruence} (hS : ValidModuli S) :
    coveredDensity S ≤ 1 := by
  unfold coveredDensity
  have hpos : (0 : ℚ) < (systemLcm S : ℚ) := Nat.cast_pos.mpr (systemLcm_pos hS)
  rw [div_le_one hpos]
  exact_mod_cast coveredCount_le (systemLcm S) S

theorem coversAllInt_iff_uncoveredCount_eq_zero {S : Finset Congruence} {L : ℕ}
    (hdiv : ModuliDivide S L) (hL : 0 < L) :
    CoversAllInt S ↔ uncoveredCount L S = 0 := by
  unfold CoversAllInt uncoveredCount uncoveredSet
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h x _
    exact not_not.mpr (h (x : ℤ))
  · intro h x
    have hL' : (L : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
    have hnn : 0 ≤ x % (L : ℤ) := Int.emod_nonneg x hL'
    have hlt : x % (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos x (by exact_mod_cast hL)
    lift (x % (L : ℤ)) to ℕ using hnn with r hr
    have hrmem : r ∈ Finset.range L := Finset.mem_range.mpr (by omega)
    have hcov : SystemCovers S (r : ℤ) := not_not.mp (h hrmem)
    rw [hr] at hcov
    exact (systemCovers_emod hdiv x).mp hcov

theorem coversAllInt_iff_coveredDensity_eq_one {S : Finset Congruence}
    (hS : ValidModuli S) :
    CoversAllInt S ↔ coveredDensity S = 1 := by
  have hL : 0 < systemLcm S := systemLcm_pos hS
  rw [coversAllInt_iff_uncoveredCount_eq_zero (moduliDivide_systemLcm S) hL]
  have hsub := one_sub_coveredDensity_eq_of_moduliDivide hS (moduliDivide_systemLcm S) hL
  have hLq : (systemLcm S : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  constructor
  · intro h0
    rw [h0] at hsub
    simp at hsub
    linarith
  · intro h1
    have hzero : (uncoveredCount (systemLcm S) S : ℚ) / (systemLcm S : ℚ) = 0 := by linarith
    rw [div_eq_zero_iff] at hzero
    rcases hzero with hz | hbad
    · exact_mod_cast hz
    · exact False.elim (hLq hbad)

/-- The sum of reciprocals of all moduli in `S`. -/
def reciprocalSum (S : Finset Congruence) : ℚ :=
  ∑ c ∈ S, (1 : ℚ) / (c.modulus : ℚ)

theorem coveredCount_singleton_self (c : Congruence) (hm : 0 < c.modulus) :
    coveredCount c.modulus {c} = 1 := by
  unfold coveredCount coveredSet
  have hmZ : (0 : ℤ) < (c.modulus : ℤ) := by exact_mod_cast hm
  have hmZne : (c.modulus : ℤ) ≠ 0 := by omega
  have hnn : 0 ≤ c.residue % (c.modulus : ℤ) := Int.emod_nonneg c.residue hmZne
  have hlt : c.residue % (c.modulus : ℤ) < (c.modulus : ℤ) := Int.emod_lt_of_pos c.residue hmZ
  lift (c.residue % (c.modulus : ℤ)) to ℕ using hnn with r₀ hr₀
  have hfilter : (Finset.range c.modulus).filter (fun x : ℕ => SystemCovers {c} (x : ℤ)) = {r₀} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, systemCovers_singleton, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hdvd⟩
      have hsub : (c.modulus : ℤ) ∣ ((x : ℤ) - (r₀ : ℤ)) := by
        have hres : (c.modulus : ℤ) ∣ (c.residue - (r₀ : ℤ)) := by
          rw [hr₀]
          refine ⟨c.residue / (c.modulus : ℤ), ?_⟩
          have hdiv := Int.emod_add_mul_ediv c.residue (c.modulus : ℤ)
          linarith
        have hsum := dvd_add hdvd hres
        have hring : ((x : ℤ) - c.residue) + (c.residue - (r₀ : ℤ)) = (x : ℤ) - (r₀ : ℤ) := by ring
        rwa [hring] at hsum
      rcases hsub with ⟨q, hq⟩
      have hr₀lt : r₀ < c.modulus := by omega
      have hq0 : q = 0 := by nlinarith
      subst hq0
      omega
    · rintro rfl
      refine ⟨by omega, ?_⟩
      unfold Congruence.Covers
      rw [hr₀]
      refine ⟨-(c.residue / (c.modulus : ℤ)), ?_⟩
      have hdiv := Int.emod_add_mul_ediv c.residue (c.modulus : ℤ)
      linarith
  rw [hfilter, Finset.card_singleton]

theorem coveredDensity_singleton (c : Congruence) (hc : 2 ≤ c.modulus) :
    coveredDensity {c} = (1 : ℚ) / (c.modulus : ℚ) := by
  have hS : ValidModuli {c} := by
    intro x hx
    rw [Finset.mem_singleton.mp hx]
    exact hc
  have hdvd : ModuliDivide {c} c.modulus := by
    intro x hx
    rw [Finset.mem_singleton.mp hx]
  rw [← coveredDensity_eq_of_moduliDivide hS hdvd (by omega),
    coveredCount_singleton_self c (by omega)]
  simp

theorem coveredCount_union_le (L : ℕ) (S₁ S₂ : Finset Congruence) :
    coveredCount L (S₁ ∪ S₂) ≤ coveredCount L S₁ + coveredCount L S₂ := by
  unfold coveredCount coveredSet
  have hsub : (Finset.range L).filter (fun x : ℕ => SystemCovers (S₁ ∪ S₂) (x : ℤ)) ⊆
      (Finset.range L).filter (fun x : ℕ => SystemCovers S₁ (x : ℤ)) ∪
        (Finset.range L).filter (fun x : ℕ => SystemCovers S₂ (x : ℤ)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_union, systemCovers_union] at hx ⊢
    rcases hx with ⟨hxr, h₁ | h₂⟩
    · exact Or.inl ⟨hxr, h₁⟩
    · exact Or.inr ⟨hxr, h₂⟩
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

theorem coveredDensity_le_reciprocalSum {S : Finset Congruence} (hS : ValidModuli S) :
    coveredDensity S ≤ reciprocalSum S := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [coveredDensity, coveredCount, coveredSet, systemLcm, reciprocalSum]
  | @insert c T hcnot ih =>
    have hc : 2 ≤ c.modulus := hS c (Finset.mem_insert_self c T)
    have hT : ValidModuli T := fun x hx => hS x (Finset.mem_insert_of_mem hx)
    have hL : 0 < systemLcm (insert c T) := systemLcm_pos hS
    have hdiv : ModuliDivide (insert c T) (systemLcm (insert c T)) :=
      moduliDivide_systemLcm (insert c T)
    have hdiv_c : ModuliDivide {c} (systemLcm (insert c T)) := fun x hx =>
      hdiv x (by simp [Finset.mem_singleton.mp hx])
    have hdiv_T : ModuliDivide T (systemLcm (insert c T)) := fun x hx =>
      hdiv x (Finset.mem_insert_of_mem hx)
    have hins : insert c T = ({c} : Finset Congruence) ∪ T := by ext x; simp
    have hcnt : coveredCount (systemLcm (insert c T)) (insert c T) ≤
        coveredCount (systemLcm (insert c T)) {c} + coveredCount (systemLcm (insert c T)) T := by
      rw [hins]
      exact coveredCount_union_le _ _ _
    have hLq : (0 : ℚ) < (systemLcm (insert c T) : ℚ) := Nat.cast_pos.mpr hL
    have hrat : (coveredCount (systemLcm (insert c T)) (insert c T) : ℚ) /
          (systemLcm (insert c T) : ℚ) ≤
        (coveredCount (systemLcm (insert c T)) {c} : ℚ) / (systemLcm (insert c T) : ℚ) +
          (coveredCount (systemLcm (insert c T)) T : ℚ) / (systemLcm (insert c T) : ℚ) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hcnt) (le_of_lt hLq)
    have hvc : ValidModuli {c} := fun x hx => by rw [Finset.mem_singleton.mp hx]; exact hc
    rw [coveredDensity_eq_of_moduliDivide hS hdiv hL] at hrat
    rw [coveredDensity_eq_of_moduliDivide hvc hdiv_c hL] at hrat
    rw [coveredDensity_eq_of_moduliDivide hT hdiv_T hL] at hrat
    rw [coveredDensity_singleton c hc] at hrat
    have hih := ih hT
    unfold reciprocalSum at hih ⊢
    rw [Finset.sum_insert hcnot]
    linarith

/-- Cross-coprime systems have coprime LCM periods. -/
theorem coprime_lcm_right_nat {a b c : ℕ}
    (h₁ : Nat.Coprime a b) (h₂ : Nat.Coprime a c) :
    Nat.Coprime a (lcm b c) :=
  (h₁.mul_right h₂).coprime_dvd_right (lcm_dvd (dvd_mul_right b c) (dvd_mul_left c b))

theorem coprime_systemLcm {S₁ S₂ : Finset Congruence}
    (hcop : ∀ c₁ ∈ S₁, ∀ c₂ ∈ S₂, Nat.Coprime c₁.modulus c₂.modulus) :
    Nat.Coprime (systemLcm S₁) (systemLcm S₂) := by
  classical
  have hleft : ∀ c₁ ∈ S₁, Nat.Coprime c₁.modulus (systemLcm S₂) := by
    intro c₁ hc₁
    revert hcop
    induction S₂ using Finset.induction_on with
    | empty =>
      intro _
      simp [systemLcm]
    | @insert c₂ T _ ih =>
      intro hcop'
      unfold systemLcm
      rw [Finset.lcm_insert]
      exact coprime_lcm_right_nat (hcop' c₁ hc₁ c₂ (Finset.mem_insert_self c₂ T))
        (ih (fun x hx y hy => hcop' x hx y (Finset.mem_insert_of_mem hy)))
  induction S₁ using Finset.induction_on with
  | empty =>
    simp [systemLcm]
  | @insert c₁ T _ ih =>
    unfold systemLcm
    rw [Finset.lcm_insert]
    refine (coprime_lcm_right_nat (hleft c₁ (Finset.mem_insert_self c₁ T)).symm ?_).symm
    exact (ih (fun x hx y hy => hcop x (Finset.mem_insert_of_mem hx) y hy)
      (fun x hx => hleft x (Finset.mem_insert_of_mem hx))).symm

/-- Chinese Remainder Theorem bijection `x ↦ (x % L₁, x % L₂)` on `range (L₁ * L₂)`. -/
theorem crt_image_range (L₁ L₂ : ℕ) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hcop : Nat.Coprime L₁ L₂) :
    (Finset.range (L₁ * L₂)).image (fun x : ℕ => (x % L₁, x % L₂)) =
      Finset.range L₁ ×ˢ Finset.range L₂ := by
  have hsub : (Finset.range (L₁ * L₂)).image (fun x : ℕ => (x % L₁, x % L₂)) ⊆
      Finset.range L₁ ×ˢ Finset.range L₂ := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt x h₁),
      Finset.mem_range.mpr (Nat.mod_lt x h₂)⟩
  have hinj : Set.InjOn (fun x : ℕ => (x % L₁, x % L₂))
      ((Finset.range (L₁ * L₂) : Finset ℕ) : Set ℕ) := by
    intro x hx y hy heq
    simp only [Finset.mem_coe, Finset.mem_range] at hx hy
    simp only [Prod.mk.injEq] at heq
    rcases le_total x y with hxy | hyx
    · have hd₁ : L₁ ∣ (y - x) := (Nat.modEq_iff_dvd' hxy).mp heq.1
      have hd₂ : L₂ ∣ (y - x) := (Nat.modEq_iff_dvd' hxy).mp heq.2
      have hd : L₁ * L₂ ∣ (y - x) := hcop.mul_dvd_of_dvd_of_dvd hd₁ hd₂
      have hlt : y - x < L₁ * L₂ := by omega
      have hzero : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hd hlt
      omega
    · have hd₁ : L₁ ∣ (x - y) := (Nat.modEq_iff_dvd' hyx).mp heq.1.symm
      have hd₂ : L₂ ∣ (x - y) := (Nat.modEq_iff_dvd' hyx).mp heq.2.symm
      have hd : L₁ * L₂ ∣ (x - y) := hcop.mul_dvd_of_dvd_of_dvd hd₁ hd₂
      have hlt : x - y < L₁ * L₂ := by omega
      have hzero : x - y = 0 := Nat.eq_zero_of_dvd_of_lt hd hlt
      omega
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range,
    Finset.card_range, Finset.card_range]

/-- Uncovered residue count factors multiplicatively across coprime periods. -/
theorem uncoveredCount_union_mul {S₁ S₂ : Finset Congruence} {L₁ L₂ : ℕ}
    (hdiv₁ : ModuliDivide S₁ L₁) (hdiv₂ : ModuliDivide S₂ L₂)
    (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hcop : Nat.Coprime L₁ L₂) :
    uncoveredCount (L₁ * L₂) (S₁ ∪ S₂) = uncoveredCount L₁ S₁ * uncoveredCount L₂ S₂ := by
  unfold uncoveredCount uncoveredSet
  have hinj : Set.InjOn (fun x : ℕ => (x % L₁, x % L₂))
      (((Finset.range (L₁ * L₂)).filter (fun x : ℕ => ¬ SystemCovers (S₁ ∪ S₂) (x : ℤ)) :
        Finset ℕ) : Set ℕ) := by
    intro x hx y hy heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx hy
    simp only [Prod.mk.injEq] at heq
    rcases le_total x y with hxy | hyx
    · have hd : L₁ * L₂ ∣ (y - x) := hcop.mul_dvd_of_dvd_of_dvd
        ((Nat.modEq_iff_dvd' hxy).mp heq.1) ((Nat.modEq_iff_dvd' hxy).mp heq.2)
      have hzero : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
      omega
    · have hd : L₁ * L₂ ∣ (x - y) := hcop.mul_dvd_of_dvd_of_dvd
        ((Nat.modEq_iff_dvd' hyx).mp heq.1.symm) ((Nat.modEq_iff_dvd' hyx).mp heq.2.symm)
      have hzero : x - y = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
      omega
  have himg : ((Finset.range (L₁ * L₂)).filter (fun x : ℕ => ¬ SystemCovers (S₁ ∪ S₂) (x : ℤ))).image
      (fun x : ℕ => (x % L₁, x % L₂)) =
      ((Finset.range L₁).filter (fun r₁ : ℕ => ¬ SystemCovers S₁ (r₁ : ℤ))) ×ˢ
        ((Finset.range L₂).filter (fun r₂ : ℕ => ¬ SystemCovers S₂ (r₂ : ℤ))) := by
    ext ⟨r₁, r₂⟩
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, systemCovers_union,
      not_or]
    constructor
    · rintro ⟨x, ⟨_, hn₁, hn₂⟩, hpair⟩
      simp only [Prod.mk.injEq] at hpair
      rcases hpair with ⟨rfl, rfl⟩
      refine ⟨⟨Finset.mem_range.mpr (Nat.mod_lt x h₁), ?_⟩,
        ⟨Finset.mem_range.mpr (Nat.mod_lt x h₂), ?_⟩⟩
      · rwa [systemCovers_natMod hdiv₁ x]
      · rwa [systemCovers_natMod hdiv₂ x]
    · rintro ⟨⟨hr₁, hn₁⟩, ⟨hr₂, hn₂⟩⟩
      have hmem : (r₁, r₂) ∈ (Finset.range (L₁ * L₂)).image (fun x : ℕ => (x % L₁, x % L₂)) := by
        rw [crt_image_range L₁ L₂ h₁ h₂ hcop]
        exact Finset.mem_product.mpr ⟨hr₁, hr₂⟩
      rcases Finset.mem_image.mp hmem with ⟨x, hx, hpair⟩
      refine ⟨x, ⟨hx, ?_, ?_⟩, hpair⟩
      · simp only [Prod.mk.injEq] at hpair
        rw [← systemCovers_natMod hdiv₁ x, hpair.1]
        exact hn₁
      · simp only [Prod.mk.injEq] at hpair
        rw [← systemCovers_natMod hdiv₂ x, hpair.2]
        exact hn₂
  rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_product]

/-- Chinese Remainder Theorem multiplicative independence law for uncovered density. -/
theorem one_sub_coveredDensity_union {S₁ S₂ : Finset Congruence}
    (hS₁ : ValidModuli S₁) (hS₂ : ValidModuli S₂)
    (hcop : ∀ c₁ ∈ S₁, ∀ c₂ ∈ S₂, Nat.Coprime c₁.modulus c₂.modulus) :
    1 - coveredDensity (S₁ ∪ S₂) = (1 - coveredDensity S₁) * (1 - coveredDensity S₂) := by
  set L₁ := systemLcm S₁
  set L₂ := systemLcm S₂
  have h₁ : 0 < L₁ := systemLcm_pos hS₁
  have h₂ : 0 < L₂ := systemLcm_pos hS₂
  have hdiv₁ : ModuliDivide S₁ L₁ := moduliDivide_systemLcm S₁
  have hdiv₂ : ModuliDivide S₂ L₂ := moduliDivide_systemLcm S₂
  have hdivU : ModuliDivide (S₁ ∪ S₂) (L₁ * L₂) := by
    intro c hc
    rcases Finset.mem_union.mp hc with h | h
    · exact dvd_mul_of_dvd_left (hdiv₁ c h) L₂
    · exact dvd_mul_of_dvd_right (hdiv₂ c h) L₁
  rw [one_sub_coveredDensity_eq_of_moduliDivide (hS₁.union hS₂) hdivU (Nat.mul_pos h₁ h₂)]
  rw [one_sub_coveredDensity_eq_of_moduliDivide hS₁ hdiv₁ h₁]
  rw [one_sub_coveredDensity_eq_of_moduliDivide hS₂ hdiv₂ h₂]
  rw [uncoveredCount_union_mul hdiv₁ hdiv₂ h₁ h₂ (coprime_systemLcm hcop)]
  have h₁q : (L₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h₂q : (L₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp

/-! ## Three-Term Coprime Bonferroni Functional (Harrington–Klein–Lowrance–Trifonov, Theorem 1.9) -/

/-- A subset `T` of congruences has pairwise coprime moduli when distinct elements of `T`
have coprime moduli. -/
def IsPairwiseCoprimeModuli (T : Finset Congruence) : Prop :=
  ∀ c₁ ∈ T, ∀ c₂ ∈ T, c₁ ≠ c₂ → Nat.Coprime c₁.modulus c₂.modulus

instance (T : Finset Congruence) : Decidable (IsPairwiseCoprimeModuli T) :=
  inferInstanceAs (Decidable (∀ c₁ ∈ T, ∀ c₂ ∈ T, c₁ ≠ c₂ → Nat.Coprime c₁.modulus c₂.modulus))

/-- Sum of `∏_{c ∈ T} (1 / c.modulus)` over all `k`-cliques `T ⊆ S` of pairwise coprime moduli. -/
def coprimeCliqueSum (k : ℕ) (S : Finset Congruence) : ℚ :=
  ∑ T ∈ (S.powersetCard k).filter IsPairwiseCoprimeModuli,
    ∏ c ∈ T, ((1 : ℚ) / (c.modulus : ℚ))

/-- Sum of `1 / (m_i * m_j)` over unordered coprime pairs `{c_i, c_j} ⊆ S`. -/
def coprimePairSum (S : Finset Congruence) : ℚ :=
  coprimeCliqueSum 2 S

/-- Sum of `1 / (m_i * m_j * m_k)` over unordered pairwise-coprime triples `{c_i, c_j, c_k} ⊆ S`. -/
def coprimeTripleSum (S : Finset Congruence) : ℚ :=
  coprimeCliqueSum 3 S

/-- The three-term coprime inclusion-exclusion upper-bound candidate `B(S)` from Theorem 1.9
and Open Problem 4 of Harrington, Klein, Lowrance, and Trifonov (`arXiv:2605.18644`). -/
def coprimeBonferroniBound (S : Finset Congruence) : ℚ :=
  reciprocalSum S - coprimePairSum S + coprimeTripleSum S

@[simp]
theorem coprimeCliqueSum_zero (S : Finset Congruence) :
    coprimeCliqueSum 0 S = 1 := by
  unfold coprimeCliqueSum
  have hpow : (S.powersetCard 0).filter IsPairwiseCoprimeModuli = {∅} := by
    rw [Finset.powersetCard_zero]
    ext T
    simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
    rintro rfl c₁ hc₁
    simp at hc₁
  rw [hpow, Finset.sum_singleton, Finset.prod_empty]

@[simp]
theorem coprimeCliqueSum_one (S : Finset Congruence) :
    coprimeCliqueSum 1 S = reciprocalSum S := by
  unfold coprimeCliqueSum reciprocalSum
  have hfilt : (S.powersetCard 1).filter IsPairwiseCoprimeModuli = S.powersetCard 1 := by
    rw [Finset.filter_eq_self]
    intro T hT c₁ hc₁ c₂ hc₂ hne
    rw [Finset.mem_powersetCard] at hT
    rcases Finset.card_eq_one.mp hT.2 with ⟨a, rfl⟩
    rw [Finset.mem_singleton] at hc₁ hc₂
    exact False.elim (hne (hc₁.trans hc₂.symm))
  rw [hfilt, Finset.powersetCard_one, Finset.sum_map]
  simp

theorem prod_inv_modulus_nonneg (T : Finset Congruence) :
    0 ≤ ∏ c ∈ T, ((1 : ℚ) / (c.modulus : ℚ)) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert c R hc ih =>
    rw [Finset.prod_insert hc]
    exact mul_nonneg (by positivity) ih

theorem coprimeCliqueSum_nonneg (k : ℕ) (S : Finset Congruence) :
    0 ≤ coprimeCliqueSum k S := by
  unfold coprimeCliqueSum
  exact Finset.sum_nonneg (fun T _ => prod_inv_modulus_nonneg T)

/-- If no two distinct elements of `S` have coprime moduli, every `k`-clique sum for `k ≥ 2` vanishes. -/
theorem coprimeCliqueSum_eq_zero_of_no_coprime {S : Finset Congruence} {k : ℕ} (hk : 2 ≤ k)
    (hno : ∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁ ≠ c₂ → ¬ Nat.Coprime c₁.modulus c₂.modulus) :
    coprimeCliqueSum k S = 0 := by
  unfold coprimeCliqueSum
  have hempty : (S.powersetCard k).filter IsPairwiseCoprimeModuli = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro T hT hpair
    rw [Finset.mem_powersetCard] at hT
    have hcard : 1 < T.card := by omega
    rcases Finset.one_lt_card.mp hcard with ⟨c₁, hc₁, c₂, hc₂, hne⟩
    exact hno c₁ (hT.1 hc₁) c₂ (hT.1 hc₂) hne (hpair c₁ hc₁ c₂ hc₂ hne)
  rw [hempty, Finset.sum_empty]

theorem isPairwiseCoprimeModuli_union {T₁ T₂ : Finset Congruence}
    (hcop : ∀ c₁ ∈ T₁, ∀ c₂ ∈ T₂, Nat.Coprime c₁.modulus c₂.modulus) :
    IsPairwiseCoprimeModuli (T₁ ∪ T₂) ↔
      IsPairwiseCoprimeModuli T₁ ∧ IsPairwiseCoprimeModuli T₂ := by
  constructor
  · intro h
    refine ⟨fun a ha b hb hne => h a (Finset.mem_union_left _ ha) b (Finset.mem_union_left _ hb) hne,
      fun a ha b hb hne => h a (Finset.mem_union_right _ ha) b (Finset.mem_union_right _ hb) hne⟩
  · rintro ⟨h₁, h₂⟩ a ha b hb hne
    rcases Finset.mem_union.mp ha with ha₁ | ha₂ <;> rcases Finset.mem_union.mp hb with hb₁ | hb₂
    · exact h₁ a ha₁ b hb₁ hne
    · exact hcop a ha₁ b hb₂
    · exact (hcop b hb₁ a ha₂).symm
    · exact h₂ a ha₂ b hb₂ hne

/-- Pairs `(i, j) ∈ ℕ × ℕ` with `i + j = k`. -/
def natAntidiag (k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (k + 1)).image (fun i => (i, k - i))

@[simp]
theorem mem_natAntidiag {k : ℕ} {p : ℕ × ℕ} :
    p ∈ natAntidiag k ↔ p.1 + p.2 = k := by
  rcases p with ⟨a, b⟩
  simp only [natAntidiag, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, rfl, rfl⟩; omega
  · intro hab; exact ⟨a, by omega, rfl, by omega⟩

/-- Vandermonde convolution of coprime clique sums across disjoint cross-coprime congruence systems. -/
theorem coprimeCliqueSum_union_of_coprime {S₁ S₂ : Finset Congruence}
    (hdisj : Disjoint S₁ S₂)
    (hcop : ∀ c₁ ∈ S₁, ∀ c₂ ∈ S₂, Nat.Coprime c₁.modulus c₂.modulus) (k : ℕ) :
    coprimeCliqueSum k (S₁ ∪ S₂) =
      ∑ p ∈ natAntidiag k, coprimeCliqueSum p.1 S₁ * coprimeCliqueSum p.2 S₂ := by
  classical
  unfold coprimeCliqueSum
  have hanti : ∑ p ∈ natAntidiag k,
      (∑ T₁ ∈ (S₁.powersetCard p.1).filter IsPairwiseCoprimeModuli,
        ∏ c ∈ T₁, ((1 : ℚ) / (c.modulus : ℚ))) *
      (∑ T₂ ∈ (S₂.powersetCard p.2).filter IsPairwiseCoprimeModuli,
        ∏ c ∈ T₂, ((1 : ℚ) / (c.modulus : ℚ))) =
      ∑ x ∈ (natAntidiag k).sigma (fun p =>
        ((S₁.powersetCard p.1).filter IsPairwiseCoprimeModuli) ×ˢ
          ((S₂.powersetCard p.2).filter IsPairwiseCoprimeModuli)),
        (∏ c ∈ x.2.1, ((1 : ℚ) / (c.modulus : ℚ))) *
          (∏ c ∈ x.2.2, ((1 : ℚ) / (c.modulus : ℚ))) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
  rw [hanti]
  refine Finset.sum_nbij'
    (fun T => ⟨((T ∩ S₁).card, (T ∩ S₂).card), (T ∩ S₁, T ∩ S₂)⟩)
    (fun x => x.2.1 ∪ x.2.2) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT
    rcases hT with ⟨⟨hTsub, hTcard⟩, hTcop⟩
    have hpart : (T ∩ S₁) ∪ (T ∩ S₂) = T := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hTsub]
    have hdT : Disjoint (T ∩ S₁) (T ∩ S₂) :=
      hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
    simp only [Finset.mem_sigma, mem_natAntidiag, Finset.mem_product,
      Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨by rw [← Finset.card_union_of_disjoint hdT, hpart, hTcard],
      ⟨⟨Finset.inter_subset_right, trivial⟩, ?_⟩, ⟨⟨Finset.inter_subset_right, trivial⟩, ?_⟩⟩
    · exact fun a ha b hb hne =>
        hTcop a (Finset.mem_of_mem_inter_left ha) b (Finset.mem_of_mem_inter_left hb) hne
    · exact fun a ha b hb hne =>
        hTcop a (Finset.mem_of_mem_inter_left ha) b (Finset.mem_of_mem_inter_left hb) hne
  · intro x hx
    simp only [Finset.mem_sigma, mem_natAntidiag, Finset.mem_product,
      Finset.mem_filter, Finset.mem_powersetCard] at hx
    rcases hx with ⟨hp, ⟨⟨h1sub, h1card⟩, h1cop⟩, ⟨⟨h2sub, h2card⟩, h2cop⟩⟩
    have hd12 : Disjoint x.2.1 x.2.2 := hdisj.mono h1sub h2sub
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.union_subset_union h1sub h2sub, ?_⟩, ?_⟩
    · rw [Finset.card_union_of_disjoint hd12, h1card, h2card, hp]
    · exact (isPairwiseCoprimeModuli_union (fun a ha b hb => hcop a (h1sub ha) b (h2sub hb))).mpr
        ⟨h1cop, h2cop⟩
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hT.1.1]
  · intro x hx
    simp only [Finset.mem_sigma, mem_natAntidiag, Finset.mem_product,
      Finset.mem_filter, Finset.mem_powersetCard] at hx
    rcases hx with ⟨_, ⟨⟨h1sub, h1card⟩, _⟩, ⟨⟨h2sub, h2card⟩, _⟩⟩
    have hi1 : (x.2.1 ∪ x.2.2) ∩ S₁ = x.2.1 := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr h1sub,
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono h2sub le_rfl), Finset.union_empty]
    have hi2 : (x.2.1 ∪ x.2.2) ∩ S₂ = x.2.2 := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr h2sub,
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono h1sub le_rfl), Finset.empty_union]
    refine Sigma.ext (Prod.ext ?_ ?_) (heq_of_eq (Prod.ext hi1 hi2))
    · simp [hi1, h1card]
    · simp [hi2, h2card]
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT
    have hpart : (T ∩ S₁) ∪ (T ∩ S₂) = T := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hT.1.1]
    have hdT : Disjoint (T ∩ S₁) (T ∩ S₂) :=
      hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
    conv_lhs => rw [← hpart]
    exact Finset.prod_union hdT

/-- Explicit expansion of `coprimeBonferroniBound (S₁ ∪ S₂)` for disjoint cross-coprime systems. -/
theorem coprimeBonferroniBound_union_of_coprime {S₁ S₂ : Finset Congruence}
    (hdisj : Disjoint S₁ S₂)
    (hcop : ∀ c₁ ∈ S₁, ∀ c₂ ∈ S₂, Nat.Coprime c₁.modulus c₂.modulus) :
    coprimeBonferroniBound (S₁ ∪ S₂) =
      (reciprocalSum S₁ + reciprocalSum S₂) -
        (coprimePairSum S₁ + reciprocalSum S₁ * reciprocalSum S₂ + coprimePairSum S₂) +
        (coprimeTripleSum S₁ + coprimePairSum S₁ * reciprocalSum S₂ +
          reciprocalSum S₁ * coprimePairSum S₂ + coprimeTripleSum S₂) := by
  have h1 := coprimeCliqueSum_union_of_coprime hdisj hcop 1
  have h2 := coprimeCliqueSum_union_of_coprime hdisj hcop 2
  have h3 := coprimeCliqueSum_union_of_coprime hdisj hcop 3
  have ha1 : natAntidiag 1 = {(0, 1), (1, 0)} := by decide
  have ha2 : natAntidiag 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  have ha3 : natAntidiag 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} := by decide
  rw [ha1] at h1
  rw [ha2] at h2
  rw [ha3] at h3
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
    OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.succ_ne_self, false_and, and_false, or_self,
    not_false_eq_true, Finset.sum_singleton, coprimeCliqueSum_zero, coprimeCliqueSum_one] at h1 h2 h3
  unfold coprimeBonferroniBound coprimePairSum coprimeTripleSum
  rw [h1, h2, h3]
  ring

end TruthMines.SmoothCoveringSystems
