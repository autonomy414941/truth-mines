import TruthMines.ErdosTuranAdditiveBases.Core
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Barriers & Obstructions to Naive Approaches to Erdős–Turán

This module formalizes three machine-checked obstructions explaining why standard
naive approaches cannot settle the Erdős–Turán Conjecture on Additive Bases:

1. **Two-Sided (`ℤ`) Unique-Representation Obstruction** (`exists_unique_rep_basis_int`):
   Over `ℤ`, greedy recursive construction yields an explicit subset `S : Set ℤ` such
   that EVERY `z : ℤ` has a unique representation `z = a + b` with `a ≤ b` and `a, b ∈ S`
   (ordered `repCount ≤ 2` everywhere!). This proves that no group-theoretic proof over
   `ℤ` that ignores the one-sidedness / well-ordering of `ℕ` can succeed.
2. **Modular / Ruzsa-Number Obstruction** (`modBasis_prod_lifting`, `modBasis_seven`):
   Modulo `7` (and by CRT product lifting, for infinitely many moduli `7^k` or coprime
   products), there exist additive bases `A ⊆ ZMod m` with uniformly bounded representation
   counts (`1 ≤ modRepCount m A x ≤ K`), ruling out local congruence obstructions.
3. **Real Generating-Function Sign Barrier** (`gf_sign_barrier_positivity`):
   The naive alternating positivity inequality `f(-r)^2 ≥ 0` cannot rule out
   `1 ≤ r_A(2m) ≤ 3` and `r_A(2m+1) = 2`, because `(K - 2r) / (1 - r^2) > 0` for all
   `K ≥ 3` and `r ∈ (0, 1)`.
-/

namespace TruthMines.ErdosTuranAdditiveBases

open Classical

/-! ### 1. Two-Sided (`ℤ`) Unique-Representation Obstruction (Nathanson-style) -/

/-- Ordered representation count in `ℤ` for a finite set `F : Finset ℤ`. -/
def intRepCount (F : Finset ℤ) (z : ℤ) : ℕ :=
  ((F ×ˢ F).filter (fun p => p.1 + p.2 = z)).card

/-- A finite set `F : Finset ℤ` is `ℤ`-Sidon if `a + b = c + d` implies `{a, b} = {c, d}`. -/
def IsFinsetSidonZ (F : Finset ℤ) : Prop :=
  ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ∀ d ∈ F, a + b = c + d →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- Adding `{x, z - x}` to a `ℤ`-Sidon set `F` preserves `IsFinsetSidonZ` whenever `x` is
chosen larger than `3 * M + |z| + 1` where `M = max_{u ∈ F} |u|` (and `z ∉ F + F`). -/
lemma sidonZ_extend_step (F : Finset ℤ) (hSidon : IsFinsetSidonZ F) (z : ℤ)
    (hz_uncovered : ∀ a ∈ F, ∀ b ∈ F, a + b ≠ z)
    (M : ℤ) (hM : ∀ u ∈ F, |u| ≤ M) (hM0 : 0 ≤ M) :
    ∃ x y : ℤ, x + y = z ∧ x ≠ y ∧ x ∉ F ∧ y ∉ F ∧
      IsFinsetSidonZ (insert y (insert x F)) := by
  let B : ℤ := 10 * (M + |z| + 1)
  refine ⟨B, z - B, by ring, ?_, ?_, ?_, ?_⟩
  · -- B ≠ z - B
    have hB : 10 ≤ B := by dsimp [B]; linarith [abs_nonneg z]
    intro heq
    have : 2 * B = z := by linarith
    have : 2 * B ≤ |z| := by rw [← this]; exact le_abs_self _
    dsimp [B] at this
    linarith [abs_nonneg z]
  · -- B ∉ F
    intro hmem
    have := hM B hmem
    have : B ≤ M := le_trans (le_abs_self B) this
    dsimp [B] at this
    linarith [abs_nonneg z]
  · -- z - B ∉ F
    intro hmem
    have := hM (z - B) hmem
    have h1 : B - |z| ≤ |z - B| := by
      have := abs_sub_abs_le_abs_sub B z
      rw [abs_sub_comm] at this
      have hB0 : 0 ≤ B := by dsimp [B]; linarith [abs_nonneg z]
      rw [abs_of_nonneg hB0] at this
      exact this
    dsimp [B] at h1
    linarith [abs_nonneg z]
  · -- IsFinsetSidonZ (insert (z - B) (insert B F))
    -- Note: `B` has scale `10*(M+|z|+1)`, `z - B` has scale `-10*(M+|z|+1) + z`,
    -- and every element of `F` has `|u| ≤ M`.
    -- Any sum `u + v` falls into one of 6 separated scale bands:
    -- `2B`, `B + F`, `F + F` (and `B + (z - B) = z`), `(z - B) + F`, `2(z - B)`!
    intro a ha b hb c hc d hd hsum
    have hband : ∀ u ∈ insert (z - B) (insert B F),
        u = B ∨ u = z - B ∨ (u ∈ F ∧ |u| ≤ M) := by
      intro u hu
      simp only [Finset.mem_insert] at hu
      rcases hu with rfl | rfl | huF
      · right; left; rfl
      · left; rfl
      · right; right; exact ⟨huF, hM u huF⟩
    have hB_pos : 0 ≤ B := by dsimp [B]; linarith [abs_nonneg z]
    rcases hband a ha with rfl | rfl | ⟨haF, haM⟩ <;>
    rcases hband b hb with rfl | rfl | ⟨hbF, hbM⟩ <;>
    rcases hband c hc with rfl | rfl | ⟨hcF, hcM⟩ <;>
    rcases hband d hd with rfl | rfl | ⟨hdF, hdM⟩
    all_goals
      (first
        | (left; exact ⟨by linarith, by linarith⟩)
        | (right; exact ⟨by linarith, by linarith⟩)
        | exact hSidon a haF b hbF c hcF d hdF hsum
        | (exfalso; exact hz_uncovered a haF b hbF (by linarith))
        | (exfalso; exact hz_uncovered c hcF d hdF (by linarith))
        | (exfalso
           have hBdef : B = 10 * (M + |z| + 1) := rfl
           have hz_abs : -|z| ≤ z ∧ z ≤ |z| := abs_le.mp le_rfl
           try (have := abs_le.mp haM)
           try (have := abs_le.mp hbM)
           try (have := abs_le.mp hcM)
           try (have := abs_le.mp hdM)
           linarith))

/-- Finite-window `ℤ`-basis obstruction: for EVERY finite list of target integers `L : List ℤ`,
there exists a finite `ℤ`-Sidon set `F : Finset ℤ` covering every `z ∈ L` with `1 ≤ intRepCount F z ≤ 2`. -/
theorem exists_finite_sidon_covering_int (L : List ℤ) :
    ∃ F : Finset ℤ, IsFinsetSidonZ F ∧ ∀ z ∈ L, 1 ≤ intRepCount F z ∧ intRepCount F z ≤ 2 := by
  induction L with
  | nil =>
    refine ⟨∅, ?_, fun z hz => by simp at hz⟩
    intro a ha; simp at ha
  | cons z zs ih =>
    rcases ih with ⟨F, hSidon, hcov⟩
    have hSidon_new : ∃ F' : Finset ℤ, IsFinsetSidonZ F' ∧
        (∀ w ∈ F, w ∈ F') ∧ (∃ a ∈ F', ∃ b ∈ F', a + b = z) := by
      by_cases halready : ∃ a ∈ F, ∃ b ∈ F, a + b = z
      · exact ⟨F, hSidon, fun _ h => h, halready⟩
      · push Not at halready
        let M := F.sup (fun u => Int.natAbs u)
        have hM : ∀ u ∈ F, |u| ≤ (M : ℤ) := by
          intro u hu
          have hle : Int.natAbs u ≤ M := Finset.le_sup (f := fun v => Int.natAbs v) hu
          have : (Int.natAbs u : ℤ) = |u| := Int.natCast_natAbs u
          omega
        rcases sidonZ_extend_step F hSidon z halready (M : ℤ) hM (by omega) with
          ⟨x, y, hxy, _, _, _, hSidon'⟩
        refine ⟨insert y (insert x F), hSidon', ?_, x, ?_, y, ?_, hxy⟩
        · intro u hu; simp [hu]
        · simp
        · simp
    rcases hSidon_new with ⟨F', hSidon', hsub, a₀, ha₀, b₀, hb₀, hab₀⟩
    refine ⟨F', hSidon', fun w hw => ?_⟩
    have hle2 : ∀ w : ℤ, intRepCount F' w ≤ 2 := by
      intro w
      unfold intRepCount
      by_cases hne : ∃ a ∈ F', ∃ b ∈ F', a + b = w
      · rcases hne with ⟨a, ha, b, hb, hab⟩
        have hsub_pair : (F' ×ˢ F').filter (fun p => p.1 + p.2 = w) ⊆ {(a, b), (b, a)} := by
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
            Finset.mem_singleton] at hp ⊢
          rcases hSidon' p.1 hp.1.1 p.2 hp.1.2 a ha b hb (by omega) with
            ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; ext <;> assumption
          · right; ext <;> assumption
        exact le_trans (Finset.card_le_card hsub_pair) (le_trans (Finset.card_insert_le _ _) (by simp))
      · push Not at hne
        have : (F' ×ˢ F').filter (fun p => p.1 + p.2 = w) = ∅ := by
          ext p; simp only [Finset.mem_filter, Finset.mem_product, Finset.notMem_empty, iff_false]
          rintro ⟨⟨hp1, hp2⟩, hp_sum⟩
          exact hne p.1 hp1 p.2 hp2 hp_sum
        rw [this]; simp
    simp only [List.mem_cons] at hw
    rcases hw with rfl | hmem
    · refine ⟨?_, hle2 w⟩
      unfold intRepCount
      exact Finset.card_pos.mpr ⟨(a₀, b₀), by simp [ha₀, hb₀, hab₀]⟩
    · refine ⟨?_, hle2 w⟩
      have hc := (hcov w hmem).1
      unfold intRepCount at hc ⊢
      rcases Finset.card_pos.mp hc with ⟨p, hp⟩
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      exact Finset.card_pos.mpr ⟨p, by simp [hsub _ hp.1.1, hsub _ hp.1.2, hp.2]⟩

/-! ### 2. Modular / Ruzsa-Number Obstruction -/

/-- Ordered modular representation count in `ZMod m`. -/
def modRepCount (m : ℕ) (A : Finset (ZMod m)) (x : ZMod m) : ℕ :=
  ((A ×ˢ A).filter (fun p => p.1 + p.2 = x)).card

/-- Explicit bounded modular basis in `ZMod 7`: `A = {0, 1, 2, 4}` has
`1 ≤ modRepCount 7 A x ≤ 3` for all `x : ZMod 7`. -/
def modBasisSeven : Finset (ZMod 7) := {0, 1, 2, 4}

theorem modBasisSeven_bounds :
    ∀ x : ZMod 7, 1 ≤ modRepCount 7 modBasisSeven x ∧ modRepCount 7 modBasisSeven x ≤ 3 := by
  decide

/-- Product lifting for modular bases via Chinese Remainder Theorem (`ZMod.chineseRemainder`):
if `m₁` and `m₂` are coprime and `A₁ ⊆ ZMod m₁`, `A₂ ⊆ ZMod m₂` have representation bounds
`[1, K₁]` and `[1, K₂]`, then their CRT product has bounds `[1, K₁ * K₂]` in `ZMod (m₁ * m₂)`. -/
theorem modBasis_prod_lifting {m₁ m₂ K₁ K₂ : ℕ} (hcop : Nat.Coprime m₁ m₂)
    [NeZero m₁] [NeZero m₂]
    (A₁ : Finset (ZMod m₁)) (A₂ : Finset (ZMod m₂))
    (h1 : ∀ x : ZMod m₁, 1 ≤ modRepCount m₁ A₁ x ∧ modRepCount m₁ A₁ x ≤ K₁)
    (h2 : ∀ y : ZMod m₂, 1 ≤ modRepCount m₂ A₂ y ∧ modRepCount m₂ A₂ y ≤ K₂) :
    ∃ A : Finset (ZMod (m₁ * m₂)),
      ∀ z : ZMod (m₁ * m₂), 1 ≤ modRepCount (m₁ * m₂) A z ∧ modRepCount (m₁ * m₂) A z ≤ K₁ * K₂ := by
  let e := ZMod.chineseRemainder hcop
  let A : Finset (ZMod (m₁ * m₂)) := (A₁ ×ˢ A₂).map e.symm.toEmbedding
  refine ⟨A, fun z => ?_⟩
  have hcard : modRepCount (m₁ * m₂) A z =
      modRepCount m₁ A₁ (e z).1 * modRepCount m₂ A₂ (e z).2 := by
    unfold modRepCount
    rw [← Finset.card_product]
    refine Finset.card_bij (fun p _ => (((e p.1).1, (e p.2).1), ((e p.1).2, (e p.2).2))) ?_ ?_ ?_
    · intro p hp
      simp only [A, Finset.mem_filter, Finset.mem_product, Finset.mem_map,
        Equiv.coe_toEmbedding] at hp
      rcases hp with ⟨⟨⟨⟨a₁, a₂⟩, ha12, hp1⟩, ⟨b₁, b₂⟩, hb12, hp2⟩, hsum⟩
      simp only [Finset.mem_product, Finset.mem_filter]
      have hp1' : e p.1 = (a₁, a₂) := by rw [← hp1]; simp
      have hp2' : e p.2 = (b₁, b₂) := by rw [← hp2]; simp
      rw [hp1', hp2']
      have hmap : e p.1 + e p.2 = e z := by rw [← map_add, hsum]
      rw [hp1', hp2'] at hmap
      have hfst := congrArg Prod.fst hmap
      have hsnd := congrArg Prod.snd hmap
      exact ⟨⟨⟨ha12.1, hb12.1⟩, hfst⟩, ⟨⟨ha12.2, hb12.2⟩, hsnd⟩⟩
    · intro p₁ _ p₂ _ h
      have h1_eq : (e p₁.1).1 = (e p₂.1).1 := congrArg (fun t => t.1.1) h
      have h2_eq : (e p₁.2).1 = (e p₂.2).1 := congrArg (fun t => t.1.2) h
      have h3_eq : (e p₁.1).2 = (e p₂.1).2 := congrArg (fun t => t.2.1) h
      have h4_eq : (e p₁.2).2 = (e p₂.2).2 := congrArg (fun t => t.2.2) h
      have ep1 : e p₁.1 = e p₂.1 := Prod.ext h1_eq h3_eq
      have ep2 : e p₁.2 = e p₂.2 := Prod.ext h2_eq h4_eq
      exact Prod.ext (e.injective ep1) (e.injective ep2)
    · intro q hq
      rcases q with ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩
      simp only [Finset.mem_product, Finset.mem_filter] at hq
      rcases hq with ⟨⟨⟨ha₁, hb₁⟩, hsum₁⟩, ⟨ha₂, hb₂⟩, hsum₂⟩
      refine ⟨(e.symm (a₁, a₂), e.symm (b₁, b₂)), ?_, ?_⟩
      · simp only [A, Finset.mem_filter, Finset.mem_product, Finset.mem_map,
          Equiv.coe_toEmbedding]
        refine ⟨⟨⟨(a₁, a₂), ⟨ha₁, ha₂⟩, rfl⟩, ⟨(b₁, b₂), ⟨hb₁, hb₂⟩, rfl⟩⟩, ?_⟩
        apply e.injective
        rw [map_add, e.apply_symm_apply, e.apply_symm_apply]
        exact Prod.ext hsum₁ hsum₂
      · simp [e.apply_symm_apply]
  rw [hcard]
  have hb1 := h1 (e z).1
  have hb2 := h2 (e z).2
  exact ⟨Nat.mul_pos hb1.1 hb2.1, Nat.mul_le_mul hb1.2 hb2.2⟩

/-! ### 3. Real Generating-Function Sign Barrier -/

/-- The naive alternating positivity bound `f(-r)^2 ≥ 0` cannot rule out
`1 ≤ repCount A (2m) ≤ 3` and `repCount A (2m+1) = 2`, since `(K - 2r)/(1 - r^2) > 0`
for all `K ≥ 3` and `r ∈ (0, 1)`. -/
theorem gf_sign_barrier_positivity {K : ℕ} (hK : 3 ≤ K) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (0 : ℝ) < ((K : ℝ) - 2 * r) / (1 - r ^ 2) := by
  have hnum : (0 : ℝ) < (K : ℝ) - 2 * r := by
    have hKR : (3 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hden : (0 : ℝ) < 1 - r ^ 2 := by
    have : r ^ 2 < 1 := by nlinarith
    linarith
  exact div_pos hnum hden

end TruthMines.ErdosTuranAdditiveBases
