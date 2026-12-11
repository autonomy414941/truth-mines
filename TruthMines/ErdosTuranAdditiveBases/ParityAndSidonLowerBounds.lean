import TruthMines.ErdosTuranAdditiveBases.Core
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs

/-!
# Parity Laws, Generalized Dirac Obstruction, and Unconditional `limsup ≥ 3`

This module establishes:
1. `repCount_odd_even`: `2 ∣ repCount A n` for all odd `n`.
2. `repCount_even_parity`: `repCount A (2 * m) % 2 = if m ∈ A then 1 else 0`.
3. `no_eventually_even_asymptotic_basis`: No asymptotic basis of order 2 has eventually
   even `repCount A n` (strictly generalizing Dirac's 1951 theorem on eventually constant `repCount`).
4. `no_eventually_constant_asymptotic_basis`: Dirac's theorem as a corollary.
5. `lindstrom_sidon_bound`: Pure-kernel proof of Lindström's (1969) Sidon bound
   `|F| ≤ k^2 + k + 1` for any Sidon set `F ⊆ [0, k^4]`.
6. `limsup_repCount_ge_three`: Unconditional pure-kernel proof that every asymptotic
   additive basis of order 2 satisfies `∀ M, ∃ n ≥ M, 3 ≤ repCount A n`.
-/

namespace TruthMines.ErdosTuranAdditiveBases

open Classical

/-- For every odd `n`, `repCount A n` is even. -/
theorem repCount_odd_even (A : Set ℕ) {n : ℕ} (hn : n % 2 = 1) :
    2 ∣ repCount A n := by
  unfold repCount
  let S := (Finset.range (n + 1)).filter (fun a => a ∈ A ∧ (n - a) ∈ A)
  let S₁ := S.filter (fun a => a < n - a)
  let S₂ := S.filter (fun a => n - a < a)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_filter]
    intro a _ h1 h2
    omega
  have hunion : S = S₁ ∪ S₂ := by
    ext a
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro ha
      have hne : a ≠ n - a := by omega
      rcases lt_trichotomy a (n - a) with hlt | heq | hgt
      · left; exact ⟨ha, hlt⟩
      · exact False.elim (hne heq)
      · right; exact ⟨ha, hgt⟩
    · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
  have hbij : S₁.card = S₂.card := by
    refine Finset.card_bij (fun a _ => n - a) ?_ ?_ ?_
    · intro a ha
      simp only [S₁, S₂, S, Finset.mem_filter, Finset.mem_range] at ha ⊢
      rcases ha with ⟨⟨han, haA, hnaA⟩, hlt⟩
      refine ⟨⟨by omega, hnaA, ?_⟩, by omega⟩
      have : n - (n - a) = a := by omega
      rw [this]
      exact haA
    · intro a₁ ha₁ a₂ ha₂ h
      simp only [S₁, S, Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
      omega
    · intro b hb
      simp only [S₁, S₂, S, Finset.mem_filter, Finset.mem_range] at hb ⊢
      rcases hb with ⟨⟨hbn, hbA, hnbA⟩, hgt⟩
      refine ⟨n - b, ⟨⟨by omega, hnbA, ?_⟩, by omega⟩, by omega⟩
      have : n - (n - b) = b := by omega
      rw [this]
      exact hbA
  have hcard : S.card = 2 * S₁.card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj, hbij, two_mul]
  exact ⟨S₁.card, hcard⟩

/-- Exact parity law at even integers: `repCount A (2 * m) % 2 = if m ∈ A then 1 else 0`. -/
theorem repCount_even_parity (A : Set ℕ) (m : ℕ) :
    repCount A (2 * m) % 2 = if m ∈ A then 1 else 0 := by
  unfold repCount
  let S := (Finset.range (2 * m + 1)).filter (fun a => a ∈ A ∧ (2 * m - a) ∈ A)
  let S₁ := S.filter (fun a => a < m)
  let S₂ := S.filter (fun a => m < a)
  let S₀ := S.filter (fun a => a = m)
  have hdisj12 : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_filter]; intro a _ h1 h2; omega
  have hdisj120 : Disjoint (S₁ ∪ S₂) S₀ := by
    rw [Finset.disjoint_left]
    intro a ha ha0
    simp only [S₁, S₂, S₀, Finset.mem_union, Finset.mem_filter] at ha ha0
    rcases ha with ⟨_, h1⟩ | ⟨_, h2⟩ <;> omega
  have hunion : S = (S₁ ∪ S₂) ∪ S₀ := by
    ext a
    simp only [S₁, S₂, S₀, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro ha
      rcases lt_trichotomy a m with hlt | heq | hgt
      · left; left; exact ⟨ha, hlt⟩
      · right; exact ⟨ha, heq⟩
      · left; right; exact ⟨ha, hgt⟩
    · rintro ((⟨ha, _⟩ | ⟨ha, _⟩) | ⟨ha, _⟩) <;> exact ha
  have hbij : S₁.card = S₂.card := by
    refine Finset.card_bij (fun a _ => 2 * m - a) ?_ ?_ ?_
    · intro a ha
      simp only [S₁, S₂, S, Finset.mem_filter, Finset.mem_range] at ha ⊢
      rcases ha with ⟨⟨ham, haA, hmaA⟩, hlt⟩
      refine ⟨⟨by omega, hmaA, ?_⟩, by omega⟩
      have : 2 * m - (2 * m - a) = a := by omega
      rw [this]
      exact haA
    · intro a₁ ha₁ a₂ ha₂ h
      simp only [S₁, S, Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
      omega
    · intro b hb
      simp only [S₁, S₂, S, Finset.mem_filter, Finset.mem_range] at hb ⊢
      rcases hb with ⟨⟨hbm, hbA, hmbA⟩, hgt⟩
      refine ⟨2 * m - b, ⟨⟨by omega, hmbA, ?_⟩, by omega⟩, by omega⟩
      have : 2 * m - (2 * m - b) = b := by omega
      rw [this]
      exact hbA
  have hS0 : S₀.card = if m ∈ A then 1 else 0 := by
    by_cases hm : m ∈ A
    · simp only [hm, ↓reduceIte]
      rw [Finset.card_eq_one]
      refine ⟨m, ?_⟩
      ext a
      simp only [S₀, S, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨_, rfl⟩; rfl
      · rintro rfl
        have hma : 2 * a - a = a := by omega
        exact ⟨⟨by omega, hm, by rw [hma]; exact hm⟩, rfl⟩
    · simp only [hm, ↓reduceIte]
      rw [Finset.card_eq_zero]
      ext a
      simp only [S₀, S, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
      rintro ⟨⟨_, haA, _⟩, rfl⟩
      exact hm haA
  have hcard : S.card = 2 * S₁.card + S₀.card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj120,
      Finset.card_union_of_disjoint hdisj12, hbij, two_mul]
  rw [hcard, hS0]
  split_ifs <;> omega

/-- Generalized Even-Representation Obstruction:
No asymptotic additive basis of order 2 can have `Even (repCount A n)` for all `n ≥ N₀`. -/
theorem no_eventually_even_asymptotic_basis (A : Set ℕ)
    (hEven : ∃ N₀ : ℕ, ∀ n ≥ N₀, Even (repCount A n)) :
    ¬ IsAsymptoticBasis2 A := by
  rintro ⟨N₁, hN₁⟩
  rcases hEven with ⟨N₀, hN₀⟩
  have hA_bdd : ∀ m : ℕ, 2 * m ≥ N₀ → m ∉ A := by
    intro m hm hmA
    have hev := hN₀ (2 * m) hm
    have hmod : repCount A (2 * m) % 2 = 0 := Nat.even_iff.mp hev
    have hpar := repCount_even_parity A m
    simp only [hmA, ↓reduceIte] at hpar
    omega
  let n := max N₁ (N₀ + 1)
  have hpos : 1 ≤ repCount A n := hN₁ n (le_max_left _ _)
  unfold repCount at hpos
  rcases Finset.card_pos.mp hpos with ⟨a, ha⟩
  simp only [Finset.mem_filter, Finset.mem_range] at ha
  have h1 : 2 * a < N₀ := by
    by_contra hge
    push Not at hge
    exact hA_bdd a hge ha.2.1
  have h2 : 2 * (n - a) < N₀ := by
    by_contra hge
    push Not at hge
    exact hA_bdd (n - a) hge ha.2.2
  have hn : N₀ + 1 ≤ n := le_max_right _ _
  omega

/-- Corollary (Dirac 1951): No asymptotic additive basis of order 2 has eventually
constant `repCount`. -/
theorem no_eventually_constant_asymptotic_basis (A : Set ℕ)
    (hConst : ∃ N₀ c : ℕ, ∀ n ≥ N₀, repCount A n = c) :
    ¬ IsAsymptoticBasis2 A := by
  intro hBasis
  rcases hConst with ⟨N₀, c, hc⟩
  rcases hBasis with ⟨N₁, hN₁⟩
  have hodd : (2 * max N₀ N₁ + 1) % 2 = 1 := by omega
  have heven_odd : 2 ∣ repCount A (2 * max N₀ N₁ + 1) := repCount_odd_even A hodd
  have heq : repCount A (2 * max N₀ N₁ + 1) = c := hc _ (by omega)
  rw [heq] at heven_odd
  have hEven : ∃ N₀ : ℕ, ∀ n ≥ N₀, Even (repCount A n) := by
    refine ⟨N₀, fun n hn => ?_⟩
    rw [hc n hn]
    exact even_iff_two_dvd.mpr heven_odd
  exact no_eventually_even_asymptotic_basis A hEven ⟨N₁, hN₁⟩

/-- A set `S : Set ℕ` is a Sidon set (`B₂`-sequence) if all pairwise sums are distinct
up to order. -/
def IsSidonSet (S : Set ℕ) : Prop :=
  ∀ a b c d : ℕ, a ∈ S → b ∈ S → c ∈ S → d ∈ S → a + b = c + d →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- If `repCount A n ≤ 2` for all `n ≥ N₀`, then `A ∩ Set.Ici N₀` is a Sidon set. -/
theorem sidon_of_repCount_le_two {A : Set ℕ} {N₀ : ℕ}
    (h : ∀ n ≥ N₀, repCount A n ≤ 2) :
    IsSidonSet (A ∩ Set.Ici N₀) := by
  intro a b c d ⟨haA, haN⟩ ⟨hbA, hbN⟩ ⟨hcA, hcN⟩ ⟨hdA, hdN⟩ hsum
  by_contra hne
  let n := a + b
  have hnab : n = a + b := rfl
  have hn : n ≥ N₀ := by rw [hnab]; exact le_trans haN (Nat.le_add_right a b)
  have hle : repCount A n ≤ 2 := h n hn
  unfold repCount at hle
  let S := (Finset.range (n + 1)).filter (fun x => x ∈ A ∧ (n - x) ∈ A)
  have haS : a ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    have hsub : n - a = b := by omega
    exact ⟨by omega, haA, by rw [hsub]; exact hbA⟩
  have hbS : b ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    have hsub : n - b = a := by omega
    exact ⟨by omega, hbA, by rw [hsub]; exact haA⟩
  have hcS : c ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    have hsub : n - c = d := by omega
    exact ⟨by omega, hcA, by rw [hsub]; exact hdA⟩
  have hdS : d ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    have hsub : n - d = c := by omega
    exact ⟨by omega, hdA, by rw [hsub]; exact hcA⟩
  by_cases hab : a = b
  · have hcd : c ≠ d := by
      intro heq
      apply hne
      left
      omega
    have hca : c ≠ a := by
      intro heq
      apply hcd
      omega
    have hda : d ≠ a := by
      intro heq
      apply hcd
      omega
    have hsub : ({a, c, d} : Finset ℕ) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hcard : ({a, c, d} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hcd]
      · simp [hca.symm, hda.symm]
    have hle_S : ({a, c, d} : Finset ℕ).card ≤ S.card := Finset.card_le_card hsub
    have hS_le : S.card ≤ 2 := hle
    omega
  · by_cases hcd : c = d
    · have hac : a ≠ c := by
        intro heq; apply hab; omega
      have hbc : b ≠ c := by
        intro heq; apply hab; omega
      have hsub : ({a, b, c} : Finset ℕ) ⊆ S := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hcard : ({a, b, c} : Finset ℕ).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hbc]
        · simp [hab, hac]
      have hle_S : ({a, b, c} : Finset ℕ).card ≤ S.card := Finset.card_le_card hsub
      have hS_le : S.card ≤ 2 := hle
      omega
    · have hac : a ≠ c := fun heq => hne (Or.inl ⟨heq, by omega⟩)
      have had : a ≠ d := fun heq => hne (Or.inr ⟨heq, by omega⟩)
      have hbc : b ≠ c := fun heq => hne (Or.inr ⟨by omega, heq⟩)
      have hbd : b ≠ d := fun heq => hne (Or.inl ⟨by omega, heq⟩)
      have hsub : ({a, b, c, d} : Finset ℕ) ⊆ S := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have hcard : ({a, b, c, d} : Finset ℕ).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hcd]
        · simp [hbc, hbd]
        · simp [hab, hac, had]
      have hle_S : ({a, b, c, d} : Finset ℕ).card ≤ S.card := Finset.card_le_card hsub
      have hS_le : S.card ≤ 2 := hle
      omega

/-- Lindström's (1969) Sidon cardinality bound:
If `F ⊆ Finset.range (X + 1)` is a Sidon set and `M ≥ 1`, then
`M * F.card ^ 2 ≤ (X + M) * (F.card + M - 1)`. -/
theorem lindstrom_sidon_ineq {F : Finset ℕ} {X M : ℕ}
    (hSidon : ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ∀ d ∈ F, a + b = c + d →
      (a = c ∧ b = d) ∨ (a = d ∧ b = c))
    (hF : ∀ a ∈ F, a ≤ X) (hM : 1 ≤ M) :
    M * F.card ^ 2 ≤ (X + M) * (F.card + M - 1) := by
  let I := Finset.range (X + M)
  let s : ℕ → ℕ := fun i => (F.filter (fun a => a ≤ i ∧ i < a + M)).card
  have hsum1 : ∑ i ∈ I, s i = M * F.card := by
    conv_lhs => simp only [s, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ a ∈ F,
        (∑ i ∈ I, if a ≤ i ∧ i < a + M then (1 : ℕ) else 0) = M := by
      intro a ha
      have haX := hF a ha
      rw [← Finset.sum_filter]
      have heq : I.filter (fun i => a ≤ i ∧ i < a + M) = Finset.Ico a (a + M) := by
        ext i
        simp only [I, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        omega
      rw [heq, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
      omega
    calc
      ∑ a ∈ F, ∑ i ∈ I, (if a ≤ i ∧ i < a + M then (1 : ℕ) else 0)
        = ∑ a ∈ F, M := Finset.sum_congr rfl hinner
      _ = F.card * M := by simp
      _ = M * F.card := mul_comm _ _
  have hsum_sq : ∑ i ∈ I, s i ^ 2 ≤ M * F.card + M * (M - 1) := by
    -- Express `s i ^ 2 = s i + #{(a, b) ∈ F × F : a ≠ b, both in window i}`
    have hdiag : ∀ i : ℕ, s i ^ 2 =
        s i + ((F ×ˢ F).filter (fun p => p.1 ≠ p.2 ∧
          p.1 ≤ i ∧ i < p.1 + M ∧ p.2 ≤ i ∧ i < p.2 + M)).card := by
      intro i
      let Fi := F.filter (fun a => a ≤ i ∧ i < a + M)
      change Fi.card ^ 2 = Fi.card + ((F ×ˢ F).filter _).card
      have hprod : (Fi ×ˢ Fi).card = Fi.card ^ 2 := by rw [Finset.card_product, sq]
      have hpart : ((F ×ˢ F).filter (fun p => p.1 ≠ p.2 ∧
            p.1 ≤ i ∧ i < p.1 + M ∧ p.2 ≤ i ∧ i < p.2 + M)) =
          (Fi ×ˢ Fi).filter (fun p => p.1 ≠ p.2) := by
        ext p
        simp only [Fi, Finset.mem_filter, Finset.mem_product]
        tauto
      rw [hpart, ← hprod]
      have hsplit : Fi ×ˢ Fi = (Fi ×ˢ Fi).filter (fun p => p.1 = p.2) ∪
          (Fi ×ˢ Fi).filter (fun p => p.1 ≠ p.2) := by
        ext p
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product]
        tauto
      have hdisj : Disjoint ((Fi ×ˢ Fi).filter (fun p => p.1 = p.2))
          ((Fi ×ˢ Fi).filter (fun p => p.1 ≠ p.2)) := by
        rw [Finset.disjoint_filter]
        intro p _ h1 h2; exact h2 h1
      have hdiag_card : ((Fi ×ˢ Fi).filter (fun p => p.1 = p.2)).card = Fi.card := by
        refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp; exact hp.1.1
        · intro p₁ hp₁ p₂ hp₂ h
          simp only [Finset.mem_filter] at hp₁ hp₂
          ext <;> [exact h; omega]
        · intro a ha
          refine ⟨(a, a), ?_, rfl⟩
          simp [ha]
      conv_lhs => rw [hsplit]
      rw [Finset.card_union_of_disjoint hdisj, hdiag_card]
    have hsum_split : ∑ i ∈ I, s i ^ 2 =
        (∑ i ∈ I, s i) +
        ∑ i ∈ I, ((F ×ˢ F).filter (fun p => p.1 ≠ p.2 ∧
          p.1 ≤ i ∧ i < p.1 + M ∧ p.2 ≤ i ∧ i < p.2 + M)).card := by
      simp_rw [hdiag, Finset.sum_add_distrib]
    rw [hsum_split, hsum1]
    refine Nat.add_le_add_left ?_ _
    -- Swap sums over `i ∈ I` and `p ∈ F ×ˢ F` with `p.1 ≠ p.2`
    let P := (F ×ˢ F).filter (fun p => p.1 ≠ p.2 ∧ p.1 < p.2 ∧ p.2 - p.1 < M)
    have hswap :
        ∑ i ∈ I, ((F ×ˢ F).filter (fun p => p.1 ≠ p.2 ∧
          p.1 ≤ i ∧ i < p.1 + M ∧ p.2 ≤ i ∧ i < p.2 + M)).card =
        2 * ∑ p ∈ P, (M - (p.2 - p.1)) := by
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
      -- Split `(F ×ˢ F)` into `p.1 < p.2` and `p.2 < p.1`
      let P' := (F ×ˢ F).filter (fun p => p.1 ≠ p.2 ∧ p.2 < p.1 ∧ p.1 - p.2 < M)
      have hfull :
          (∑ p ∈ F ×ˢ F, ∑ i ∈ I,
            if p.1 ≠ p.2 ∧ p.1 ≤ i ∧ i < p.1 + M ∧ p.2 ≤ i ∧ i < p.2 + M then (1 : ℕ) else 0) =
          (∑ p ∈ P, (M - (p.2 - p.1))) + ∑ p ∈ P', (M - (p.1 - p.2)) := by
        have hP_sub : P ⊆ F ×ˢ F := Finset.filter_subset _ _
        have hP'_sub : P' ⊆ F ×ˢ F := Finset.filter_subset _ _
        have hdisjPP' : Disjoint P P' := by
          rw [Finset.disjoint_filter]
          intro p _ h1 h2; omega
        have hout : ∀ p ∈ F ×ˢ F, p ∉ P ∪ P' →
            (∑ i ∈ I, if p.1 ≠ p.2 ∧ p.1 ≤ i ∧ i < p.1 + M ∧ p.2 ≤ i ∧ i < p.2 + M then (1 : ℕ) else 0) = 0 := by
          intro p hp hnot
          rw [Finset.sum_eq_zero]
          intro i _
          simp only [P, P', Finset.mem_union, Finset.mem_filter, not_or, not_and] at hnot
          split_ifs with hi
          · exfalso
            rcases hi with ⟨hne, _, _, _, _⟩
            rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
            · have : ¬ p.2 - p.1 < M := fun hm => hnot.1 hp hne hlt hm
              omega
            · exact hne heq
            · have : ¬ p.1 - p.2 < M := fun hm => hnot.2 hp hne hgt hm
              omega
          · rfl
        rw [← Finset.sum_subset (Finset.union_subset hP_sub hP'_sub) hout,
          Finset.sum_union hdisjPP']
        congr 1
        · refine Finset.sum_congr rfl fun p hp => ?_
          simp only [P, Finset.mem_filter, Finset.mem_product] at hp
          have hp2 : p.2 ≤ X := hF p.2 hp.1.2
          rw [← Finset.sum_filter]
          have heq : (I.filter (fun i => p.1 ≠ p.2 ∧ p.1 ≤ i ∧ i < p.1 + M ∧ p.2 ≤ i ∧ i < p.2 + M)) =
              Finset.Ico p.2 (p.1 + M) := by
            ext i
            simp only [I, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
            omega
          rw [heq, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
          omega
        · refine Finset.sum_congr rfl fun p hp => ?_
          simp only [P', Finset.mem_filter, Finset.mem_product] at hp
          have hp1 : p.1 ≤ X := hF p.1 hp.1.1
          rw [← Finset.sum_filter]
          have heq : (I.filter (fun i => p.1 ≠ p.2 ∧ p.1 ≤ i ∧ i < p.1 + M ∧ p.2 ≤ i ∧ i < p.2 + M)) =
              Finset.Ico p.1 (p.2 + M) := by
            ext i
            simp only [I, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
            omega
          rw [heq, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
          omega
      have hsym : ∑ p ∈ P', (M - (p.1 - p.2)) = ∑ p ∈ P, (M - (p.2 - p.1)) := by
        refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [P, P', Finset.mem_filter, Finset.mem_product] at hp ⊢
          exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.1.symm, hp.2.2⟩
        · intro p₁ _ p₂ _ h
          ext <;> [exact congrArg Prod.snd h; exact congrArg Prod.fst h]
        · intro q hq
          refine ⟨(q.2, q.1), ?_, rfl⟩
          simp only [P, P', Finset.mem_filter, Finset.mem_product] at hq ⊢
          exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2.1.symm, hq.2.2⟩
        · intro p _; rfl
      rw [hfull, hsym, two_mul]
    rw [hswap]
    -- Map `p ∈ P` injectively to `p.2 - p.1 ∈ Finset.Ico 1 M`
    have hinj : ∑ p ∈ P, (M - (p.2 - p.1)) ≤ ∑ d ∈ Finset.Ico 1 M, (M - d) := by
      have hinj_on : Set.InjOn (fun p : ℕ × ℕ => p.2 - p.1) P := by
        intro p₁ hp₁ p₂ hp₂ hd
        simp only [P, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product] at hp₁ hp₂
        dsimp only at hd
        have hsum : p₁.1 + p₂.2 = p₁.2 + p₂.1 := by omega
        rcases hSidon p₁.1 hp₁.1.1 p₂.2 hp₂.1.2 p₁.2 hp₁.1.2 p₂.1 hp₂.1.1 hsum with
          ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact absurd h1 hp₁.2.1
        · ext <;> [exact h1; exact h2.symm]
      rw [← Finset.sum_image (f := fun d => M - d) (by
        intro p₁ hp₁ p₂ hp₂ hd
        exact hinj_on hp₁ hp₂ hd)]
      refine Finset.sum_le_sum_of_subset ?_
      intro d hd
      simp only [Finset.mem_image, P, Finset.mem_filter] at hd
      rcases hd with ⟨p, hp, rfl⟩
      simp only [Finset.mem_Ico]
      omega
    have htri : 2 * ∑ d ∈ Finset.Ico 1 M, (M - d) = M * (M - 1) := by
      have h1 : ∑ d ∈ Finset.Ico 1 M, (M - d) = ∑ j ∈ Finset.Ico 1 M, j := by
        refine Finset.sum_bij (fun d _ => M - d) ?_ ?_ ?_ ?_
        · intro d hd; simp only [Finset.mem_Ico] at hd ⊢; omega
        · intro d₁ hd₁ d₂ hd₂ h; simp only [Finset.mem_Ico] at hd₁ hd₂; omega
        · intro j hj
          simp only [Finset.mem_Ico] at hj
          refine ⟨M - j, ?_, by omega⟩
          simp only [Finset.mem_Ico]; omega
        · intro d _; rfl
      have h2 : ∑ j ∈ Finset.Ico 1 M, j = ∑ j ∈ Finset.range M, j := by
        rcases M with _ | m
        · simp
        · have : Finset.range (m + 1) = insert 0 (Finset.Ico 1 (m + 1)) := by
            ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
          rw [this, Finset.sum_insert (by simp), zero_add]
      rw [h1, h2, mul_comm, Finset.sum_range_id_mul_two]
    exact le_trans (Nat.mul_le_mul_left 2 hinj) (le_of_eq htri)
  -- Cauchy-Schwarz: `(∑ s i)^2 ≤ I.card * ∑ (s i)^2`
  have hcs : (∑ i ∈ I, s i) ^ 2 ≤ I.card * ∑ i ∈ I, s i ^ 2 := by
    simpa [one_mul, sq] using
      (Finset.sum_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℕ)) s)
  rw [hsum1] at hcs
  have hI : I.card = X + M := Finset.card_range (X + M)
  rw [hI] at hcs
  have hmul : (M * F.card) ^ 2 ≤ (X + M) * (M * F.card + M * (M - 1)) :=
    le_trans hcs (Nat.mul_le_mul_left _ hsum_sq)
  have hfactor : M * (M * F.card ^ 2) = (M * F.card) ^ 2 := by ring
  have hfactor2 : M * ((X + M) * (F.card + M - 1)) = (X + M) * (M * F.card + M * (M - 1)) := by
    rcases M with _ | m
    · omega
    · have hadd : F.card + (m + 1) - 1 = F.card + m := by omega
      rw [hadd, Nat.add_sub_cancel]
      ring
  rw [← hfactor, ← hfactor2] at hmul
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

/-- Lindström's explicit bound on `[0, k^4]`: every Sidon set `F ⊆ [0, k^4]` satisfies
`F.card ≤ k^2 + k + 1` for all `k ≥ 1`. -/
theorem lindstrom_sidon_bound {F : Finset ℕ} {k : ℕ}
    (hSidon : ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ∀ d ∈ F, a + b = c + d →
      (a = c ∧ b = d) ∨ (a = d ∧ b = c))
    (hF : ∀ a ∈ F, a ≤ k ^ 4) (hk : 1 ≤ k) :
    F.card ≤ k ^ 2 + k + 1 := by
  by_contra hgt
  push Not at hgt
  have hineq := lindstrom_sidon_ineq hSidon hF (show 1 ≤ k ^ 3 from Nat.one_le_pow 3 k hk)
  have hgt' : k ^ 2 + k + 2 ≤ F.card := hgt
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hgt'
  rw [ht] at hineq
  have hsub : k ^ 2 + k + 2 + t + k ^ 3 - 1 = k ^ 2 + k + 1 + t + k ^ 3 := by omega
  rw [hsub] at hineq
  zify at hineq
  have hk_pos : (0 : ℤ) < k := by positivity
  have ht_nonneg : (0 : ℤ) ≤ t := by positivity
  have hdiff :
      (k : ℤ) ^ 3 * ((k : ℤ) ^ 2 + k + 2 + t) ^ 2 -
        ((k : ℤ) ^ 4 + k ^ 3) * (k ^ 2 + k + 1 + t + k ^ 3) =
      k ^ 3 * (k ^ 2 + 2 * (k ^ 2 + k + 1) + t * (2 * k ^ 2 + k + 1) + (1 + t) ^ 2) := by
    ring
  have hpos : (0 : ℤ) <
      k ^ 3 * (k ^ 2 + 2 * (k ^ 2 + k + 1) + t * (2 * k ^ 2 + k + 1) + (1 + t) ^ 2) := by
    positivity
  linarith

private lemma two_mul_card_pairs_le (F : Finset ℕ) :
    2 * ((F ×ˢ F).filter (fun p => p.1 ≤ p.2)).card ≤ F.card * (F.card + 1) := by
  let S_pair := (F ×ˢ F).filter (fun p => p.1 ≤ p.2)
  have hswap_card : ((F ×ˢ F).filter (fun p => p.2 ≤ p.1)).card = S_pair.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp; simp only [S_pair, Finset.mem_filter, Finset.mem_product] at hp ⊢; tauto
    · intro p₁ _ p₂ _ h; ext <;> [exact congrArg Prod.snd h; exact congrArg Prod.fst h]
    · intro q hq; refine ⟨(q.2, q.1), ?_, rfl⟩
      simp only [S_pair, Finset.mem_filter, Finset.mem_product] at hq ⊢; tauto
  have hunion : F ×ˢ F = S_pair ∪ (F ×ˢ F).filter (fun p => p.2 ≤ p.1) := by
    ext p; simp only [S_pair, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · intro hp; rcases le_total p.1 p.2 with h | h <;> [left; right] <;> exact ⟨hp, h⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hinter_le : (S_pair ∩ (F ×ˢ F).filter (fun p => p.2 ≤ p.1)).card ≤ F.card := by
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro p hp
      simp only [S_pair, Finset.mem_coe, Finset.mem_inter, Finset.mem_filter,
        Finset.mem_product] at hp
      exact hp.1.1.1
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [S_pair, Finset.mem_coe, Finset.mem_inter, Finset.mem_filter,
        Finset.mem_product] at hp₁ hp₂
      ext <;> [exact h; omega]
  have hcu := Finset.card_union_add_card_inter S_pair ((F ×ˢ F).filter (fun p => p.2 ≤ p.1))
  rw [← hunion, Finset.card_product, hswap_card] at hcu
  dsimp only [S_pair] at hcu hinter_le
  have hmul : F.card * (F.card + 1) = F.card * F.card + F.card := by ring
  linarith [hcu, hinter_le, hmul]

/-- Unconditional pure-kernel proof that every asymptotic additive basis of order 2
satisfies `limsup repCount A n ≥ 3` (`∀ M, ∃ n ≥ M, 3 ≤ repCount A n`). -/
theorem limsup_repCount_ge_three (A : Set ℕ) (hBasis : IsAsymptoticBasis2 A) :
    ∀ M : ℕ, ∃ n ≥ M, 3 ≤ repCount A n := by
  intro M
  by_contra hno
  push Not at hno
  rcases hBasis with ⟨N₁, hN₁⟩
  let N₀ := max N₁ M
  have hle2 : ∀ n ≥ N₀, repCount A n ≤ 2 := fun n hn =>
    Nat.lt_succ_iff.mp (hno n (le_trans (le_max_right N₁ M) hn))
  have hge1 : ∀ n ≥ N₀, 1 ≤ repCount A n := fun n hn =>
    hN₁ n (le_trans (le_max_left N₁ M) hn)
  have hSidon : IsSidonSet (A ∩ Set.Ici N₀) := sidon_of_repCount_le_two hle2
  let k := 4 * N₀ + 20
  let X := k ^ 4
  let F := (Finset.range (X + 1)).filter (fun a => a ∈ A ∧ N₀ ≤ a)
  have hFSidon : ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ∀ d ∈ F, a + b = c + d →
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
    intro a ha b hb c hc d hd hsum
    simp only [F, Finset.mem_filter] at ha hb hc hd
    exact hSidon a b c d ⟨ha.2.1, ha.2.2⟩ ⟨hb.2.1, hb.2.2⟩ ⟨hc.2.1, hc.2.2⟩ ⟨hd.2.1, hd.2.2⟩ hsum
  have hF_le : ∀ a ∈ F, a ≤ X := by
    intro a ha
    simp only [F, Finset.mem_filter, Finset.mem_range] at ha
    omega
  have hFcard : F.card ≤ k ^ 2 + k + 1 :=
    lindstrom_sidon_bound hFSidon hF_le (by omega)
  let A_all := (Finset.range (X + 1)).filter (fun a => a ∈ A)
  have hA_all_card : A_all.card ≤ N₀ + F.card := by
    have hsub : A_all ⊆ Finset.range N₀ ∪ F := by
      intro a ha
      simp only [A_all, F, Finset.mem_filter, Finset.mem_range, Finset.mem_union] at ha ⊢
      by_cases h : a < N₀
      · left; exact h
      · right; exact ⟨ha.1, ha.2, by omega⟩
    exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (by simp))
  let S_pair := (F ×ˢ F).filter (fun p => p.1 ≤ p.2)
  have hS_pair_card : 2 * S_pair.card ≤ F.card * (F.card + 1) :=
    two_mul_card_pairs_le F
  let S_small := Finset.range N₀ ×ˢ A_all
  have hcover : Finset.Icc N₀ X ⊆
      S_pair.image (fun p => p.1 + p.2) ∪ S_small.image (fun p => p.1 + p.2) := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    have hpos : 1 ≤ repCount A n := hge1 n hn.1
    unfold repCount at hpos
    rcases Finset.card_pos.mp hpos with ⟨a, ha⟩
    simp only [Finset.mem_filter, Finset.mem_range] at ha
    let b := n - a
    have hsum : a + b = n := by omega
    have haX : a ≤ X := by omega
    have hbX : b ≤ X := by omega
    simp only [Finset.mem_union, Finset.mem_image]
    by_cases haN : N₀ ≤ a
    · by_cases hbN : N₀ ≤ b
      · left
        rcases le_total a b with hab | hba
        · refine ⟨(a, b), ?_, hsum⟩
          simp only [S_pair, F, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          exact ⟨⟨⟨by omega, ha.2.1, haN⟩, ⟨by omega, ha.2.2, hbN⟩⟩, hab⟩
        · refine ⟨(b, a), ?_, by omega⟩
          simp only [S_pair, F, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          exact ⟨⟨⟨by omega, ha.2.2, hbN⟩, ⟨by omega, ha.2.1, haN⟩⟩, hba⟩
      · right
        refine ⟨(b, a), ?_, by omega⟩
        simp only [S_small, A_all, Finset.mem_product, Finset.mem_range, Finset.mem_filter]
        exact ⟨by omega, by omega, ha.2.1⟩
    · right
      refine ⟨(a, b), ?_, hsum⟩
      simp only [S_small, A_all, Finset.mem_product, Finset.mem_range, Finset.mem_filter]
      exact ⟨by omega, by omega, ha.2.2⟩
  have hcard_Icc : (Finset.Icc N₀ X).card ≤
      S_pair.card + S_small.card := by
    refine le_trans (Finset.card_le_card hcover) ?_
    exact le_trans (Finset.card_union_le _ _)
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  rw [Nat.card_Icc] at hcard_Icc
  have hS_small_card : S_small.card = N₀ * A_all.card := by
    simp [S_small, Finset.card_product]
  have h2 : 2 * (X + 1 - N₀) ≤ F.card * (F.card + 1) + 2 * N₀ * (N₀ + F.card) := by
    have : 2 * S_small.card ≤ 2 * N₀ * (N₀ + F.card) := by
      rw [hS_small_card]
      have := Nat.mul_le_mul_left (2 * N₀) hA_all_card
      linarith
    omega
  have hF_prod : F.card * (F.card + 1) ≤ (k ^ 2 + k + 1) * (k ^ 2 + k + 2) :=
    Nat.mul_le_mul hFcard (Nat.add_le_add_right hFcard 1)
  have hN_term : 2 * N₀ * (N₀ + F.card) ≤ 2 * N₀ * (N₀ + (k ^ 2 + k + 1)) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_left hFcard _)
  have hcomb : 2 * (X + 1 - N₀) ≤
      (k ^ 2 + k + 1) * (k ^ 2 + k + 2) + 2 * N₀ * (N₀ + (k ^ 2 + k + 1)) := by
    omega
  have hN0_le_X : N₀ ≤ X + 1 := by
    have hk_le : k ≤ X := Nat.le_self_pow (by decide) k
    dsimp [k] at hk_le
    omega
  have hcontra :
      (k ^ 2 + k + 1) * (k ^ 2 + k + 2) + 2 * N₀ * (N₀ + (k ^ 2 + k + 1)) < 2 * (X + 1 - N₀) := by
    zify [hN0_le_X]
    dsimp [X, k]
    have hN0_nonneg : (0 : ℤ) ≤ N₀ := by positivity
    have hpoly :
        2 * ((4 * (N₀ : ℤ) + 20) ^ 4 + 1 - N₀) -
          (((4 * N₀ + 20) ^ 2 + (4 * N₀ + 20) + 1) * ((4 * N₀ + 20) ^ 2 + (4 * N₀ + 20) + 2) +
            2 * N₀ * (N₀ + ((4 * N₀ + 20) ^ 2 + (4 * N₀ + 20) + 1))) =
        256 * N₀ ^ 4 + 4960 * N₀ ^ 3 + 36086 * N₀ ^ 2 + 116904 * N₀ + 142340 := by
      ring
    have hpos : (0 : ℤ) <
        256 * N₀ ^ 4 + 4960 * N₀ ^ 3 + 36086 * N₀ ^ 2 + 116904 * N₀ + 142340 := by
      positivity
    linarith
  omega

end TruthMines.ErdosTuranAdditiveBases
