module

public import TruthMines.Combinatorics.LinearEquationColorings.Statement
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Sequence Colourings and Dual-Functional Machinery for `LinearEquationColorings`
-/

@[expose] public section

namespace TruthMines.Combinatorics.LinearEquationColorings

/-! ## Colouring of sequences -/

section Sequences

variable {K : Type*} [Field K]

/-- The least positive index at which the sequence `s` is non-zero (`0` if there is none). -/
noncomputable def firstNz (s : ℕ → K) : ℕ := sInf {j | 1 ≤ j ∧ s j ≠ 0}

lemma firstNz_spec {s : ℕ → K} (h : ∃ j, 1 ≤ j ∧ s j ≠ 0) :
    1 ≤ firstNz s ∧ s (firstNz s) ≠ 0 :=
  Nat.sInf_mem h

lemma firstNz_le {s : ℕ → K} {j : ℕ} (h1 : 1 ≤ j) (hj : s j ≠ 0) : firstNz s ≤ j :=
  Nat.sInf_le ⟨h1, hj⟩

lemma eq_zero_of_lt_firstNz {s : ℕ → K} {j : ℕ} (h1 : 1 ≤ j) (hj : j < firstNz s) :
    s j = 0 := by
  by_contra hne
  exact absurd (firstNz_le h1 hne) (not_le.mpr hj)

open Classical in
/-- The colour of a sequence: `inl (s 0)` if `s 1 ≠ 0`, and otherwise `inr (v % 2, s v)` for
the least positive index `v` with `s v ≠ 0`. Sequences vanishing at every positive index get
the arbitrary colour `inl 0`. -/
noncomputable def seqColour (s : ℕ → K) : K ⊕ (Fin 2 × Kˣ) :=
  if s 1 ≠ 0 then Sum.inl (s 0)
  else if h : s (firstNz s) = 0 then Sum.inl 0
  else Sum.inr (⟨firstNz s % 2, Nat.mod_lt _ two_pos⟩, Units.mk0 _ h)

lemma seqColour_of_ne_zero {s : ℕ → K} (h : s 1 ≠ 0) : seqColour s = Sum.inl (s 0) := by
  simp [seqColour, h]

lemma seqColour_of_eq_zero {s : ℕ → K} (h1 : s 1 = 0) (h : ∃ j, 1 ≤ j ∧ s j ≠ 0) :
    seqColour s =
      Sum.inr (⟨firstNz s % 2, Nat.mod_lt _ two_pos⟩, Units.mk0 _ (firstNz_spec h).2) := by
  simp [seqColour, h1, (firstNz_spec h).2]

/-- No three sequences with non-zero terms at positive indices that satisfy
`b₁ X j + b₂ Y j = Z (j + 1) + (b₁ + b₂) Z j` for every `j` share a colour. -/
theorem seqColour_not_mono {b₁ b₂ : K} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (hb : b₁ + b₂ ≠ 0)
    {X Y Z : ℕ → K} (hX : ∃ j, 1 ≤ j ∧ X j ≠ 0) (hY : ∃ j, 1 ≤ j ∧ Y j ≠ 0)
    (hZ : ∃ j, 1 ≤ j ∧ Z j ≠ 0)
    (hrel : ∀ j, b₁ * X j + b₂ * Y j = Z (j + 1) + (b₁ + b₂) * Z j) :
    ¬ (seqColour X = seqColour Y ∧ seqColour Y = seqColour Z) := by
  rintro ⟨hxy, hyz⟩
  by_cases hX1 : X 1 = 0
  · have hY1 : Y 1 = 0 := by
      by_contra hY1
      rw [seqColour_of_eq_zero hX1 hX, seqColour_of_ne_zero hY1] at hxy
      exact Sum.inr_ne_inl hxy
    have hZ1 : Z 1 = 0 := by
      by_contra hZ1
      rw [seqColour_of_eq_zero hY1 hY, seqColour_of_ne_zero hZ1] at hyz
      exact Sum.inr_ne_inl hyz
    rw [seqColour_of_eq_zero hX1 hX, seqColour_of_eq_zero hY1 hY] at hxy
    rw [seqColour_of_eq_zero hY1 hY, seqColour_of_eq_zero hZ1 hZ] at hyz
    simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq, Units.mk0_inj] at hxy hyz
    obtain ⟨hpxy, htxy⟩ := hxy
    obtain ⟨hpyz, -⟩ := hyz
    obtain ⟨hvx, hXv⟩ := firstNz_spec hX
    obtain ⟨hvy, hYv⟩ := firstNz_spec hY
    obtain ⟨hvz, hZv⟩ := firstNz_spec hZ
    obtain ⟨m, hmx, hmy, hm⟩ : ∃ m, m ≤ firstNz X ∧ m ≤ firstNz Y ∧
        (m = firstNz X ∧ firstNz X ≤ firstNz Y ∨ m = firstNz Y ∧ firstNz Y ≤ firstNz X) := by
      rcases le_total (firstNz X) (firstNz Y) with h | h
      · exact ⟨firstNz X, le_rfl, h, Or.inl ⟨rfl, h⟩⟩
      · exact ⟨firstNz Y, h, le_rfl, Or.inr ⟨rfl, h⟩⟩
    have hm1 : 1 ≤ m := by omega
    have hZzero : ∀ j, 1 ≤ j → j ≤ m → Z j = 0 := by
      intro j hj1 hjm
      induction j with
      | zero => omega
      | succ i ih =>
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · exact hZ1
        · have h := hrel i
          rw [eq_zero_of_lt_firstNz hi (by omega : i < firstNz X),
            eq_zero_of_lt_firstNz hi (by omega : i < firstNz Y), ih hi (by omega)] at h
          simpa using h.symm
    have hZm : Z (m + 1) ≠ 0 := by
      have h := hrel m
      rw [hZzero m hm1 le_rfl, mul_zero, add_zero] at h
      rw [← h]
      rcases lt_trichotomy (firstNz X) (firstNz Y) with hlt | heq | hgt
      · have hm' : m = firstNz X := by omega
        rw [eq_zero_of_lt_firstNz hm1 (by omega : m < firstNz Y), mul_zero, add_zero, hm']
        exact mul_ne_zero hb₁ hXv
      · have hmX : m = firstNz X := by omega
        have hmY : m = firstNz Y := by omega
        have hXY : X m = Y m := by rw [hmX, htxy, ← heq]
        rw [hXY, ← add_mul, hmY]
        exact mul_ne_zero hb hYv
      · have hm' : m = firstNz Y := by omega
        rw [eq_zero_of_lt_firstNz hm1 (by omega : m < firstNz X), mul_zero, zero_add, hm']
        exact mul_ne_zero hb₂ hYv
    have hvzm : firstNz Z = m + 1 := by
      have hle := firstNz_le (by omega : 1 ≤ m + 1) hZm
      by_contra hne
      exact hZv (hZzero _ hvz (by omega))
    omega
  · have hY1 : Y 1 ≠ 0 := by
      intro hY1
      rw [seqColour_of_ne_zero hX1, seqColour_of_eq_zero hY1 hY] at hxy
      exact Sum.inl_ne_inr hxy
    have hZ1 : Z 1 ≠ 0 := by
      intro hZ1
      rw [seqColour_of_ne_zero hY1, seqColour_of_eq_zero hZ1 hZ] at hyz
      exact Sum.inl_ne_inr hyz
    rw [seqColour_of_ne_zero hX1, seqColour_of_ne_zero hY1, Sum.inl.injEq] at hxy
    rw [seqColour_of_ne_zero hY1, seqColour_of_ne_zero hZ1, Sum.inl.injEq] at hyz
    exact hZ1 (by linear_combination -(hrel 0) + b₁ * hxy + (b₁ + b₂) * hyz)

/-- The version of `seqColour_not_mono` with `n` coefficients `b i` whose non-empty subset sums
are non-zero: no sequences `X i` and `Z` with non-zero terms at positive indices that satisfy
`∑ i, b i * X i j = Z (j + 1) + (∑ i, b i) * Z j` for every `j` share a colour. -/
theorem seqColour_not_mono_sum {n : ℕ} {b : Fin n → K}
    (hb : ∀ s : Finset (Fin n), s.Nonempty → ∑ i ∈ s, b i ≠ 0)
    {X : Fin n → ℕ → K} {Z : ℕ → K} (hX : ∀ i, ∃ j, 1 ≤ j ∧ X i j ≠ 0)
    (hZ : ∃ j, 1 ≤ j ∧ Z j ≠ 0)
    (hrel : ∀ j, ∑ i, b i * X i j = Z (j + 1) + (∑ i, b i) * Z j) :
    ¬ ∀ i, seqColour (X i) = seqColour Z := by
  intro hcol
  by_cases hZ1 : Z 1 = 0
  · have hX1 : ∀ i, X i 1 = 0 := by
      intro i
      by_contra hX1
      have h := hcol i
      rw [seqColour_of_ne_zero hX1, seqColour_of_eq_zero hZ1 hZ] at h
      exact Sum.inl_ne_inr h
    have hcol' : ∀ i, firstNz (X i) % 2 = firstNz Z % 2 ∧
        X i (firstNz (X i)) = Z (firstNz Z) := by
      intro i
      have h := hcol i
      rw [seqColour_of_eq_zero (hX1 i) (hX i), seqColour_of_eq_zero hZ1 hZ] at h
      simpa only [Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq, Units.mk0_inj] using h
    obtain ⟨hvz, hZv⟩ := firstNz_spec hZ
    rcases isEmpty_or_nonempty (Fin n) with hn | hn
    · have h := hrel (firstNz Z - 1)
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_mul, add_zero] at h
      rw [Nat.sub_add_cancel hvz] at h
      exact hZv h.symm
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ (fun i => firstNz (X i))
      Finset.univ_nonempty
    set m := firstNz (X i₀) with hmdef
    have hm1 : 1 ≤ m := (firstNz_spec (hX i₀)).1
    have hlow : ∀ i j, 1 ≤ j → j < m → X i j = 0 := fun i j hj1 hjm =>
      eq_zero_of_lt_firstNz hj1 (lt_of_lt_of_le hjm (hi₀ i (Finset.mem_univ i)))
    have hZzero : ∀ j, 1 ≤ j → j ≤ m → Z j = 0 := by
      intro j hj1 hjm
      induction j with
      | zero => omega
      | succ i ih =>
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · exact hZ1
        · have h := hrel i
          rw [Finset.sum_eq_zero (fun k _ => by rw [hlow k i hi (by omega), mul_zero]),
            ih hi (by omega)] at h
          simpa using h.symm
    have hZm : Z (m + 1) ≠ 0 := by
      have h := hrel m
      rw [hZzero m hm1 le_rfl, mul_zero, add_zero] at h
      have hterm : ∀ i, b i * X i m =
          if firstNz (X i) = m then b i * Z (firstNz Z) else 0 := by
        intro i
        split_ifs with hi
        · rw [← (hcol' i).2, hi]
        · rw [eq_zero_of_lt_firstNz hm1
            (lt_of_le_of_ne (hi₀ i (Finset.mem_univ i)) (Ne.symm hi)), mul_zero]
      rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.sum_filter, ← Finset.sum_mul]
        at h
      rw [← h]
      exact mul_ne_zero (hb _ ⟨i₀, by simp [hmdef]⟩) hZv
    have hvzm : firstNz Z = m + 1 := by
      have hle := firstNz_le (by omega : 1 ≤ m + 1) hZm
      by_contra hne
      exact hZv (hZzero _ hvz (by omega))
    have hpar := (hcol' i₀).1
    rw [← hmdef, hvzm] at hpar
    omega
  · have h0 : ∀ i, X i 0 = Z 0 := by
      intro i
      have h := hcol i
      by_cases hX1 : X i 1 = 0
      · rw [seqColour_of_eq_zero hX1 (hX i), seqColour_of_ne_zero hZ1] at h
        exact absurd h Sum.inr_ne_inl
      · rw [seqColour_of_ne_zero hX1, seqColour_of_ne_zero hZ1, Sum.inl.injEq] at h
        exact h
    have h := hrel 0
    simp only [h0, ← Finset.sum_mul] at h
    exact hZ1 (by linear_combination -h)

/-- The colour type `K ⊕ (Fin 2 × Kˣ)` has `3 p - 2` elements for `K = ZMod p`. -/
lemma card_colour (p : ℕ) [Fact p.Prime] :
    Fintype.card (ZMod p ⊕ (Fin 2 × (ZMod p)ˣ)) = 3 * p - 2 := by
  have hp := (Fact.out : p.Prime).two_le
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ZMod.card, ZMod.card_units]
  omega

end Sequences

/-! ## The field colouring -/

section Field

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F]

/-- If `π` generates `F` as a `ZMod p`-algebra and `ℓ` is a non-zero `ZMod p`-linear functional,
then every non-zero `x` has `ℓ (π ^ j * x) ≠ 0` for some `j ≥ 1`. -/
lemma exists_pos_apply_ne_zero {π : F} (hπ : Algebra.adjoin (ZMod p) {π} = ⊤) (hπ0 : π ≠ 0)
    (ℓ : Module.Dual (ZMod p) F) (hℓ : ℓ 1 ≠ 0) {x : F} (hx : x ≠ 0) :
    ∃ j, 1 ≤ j ∧ ℓ (π ^ j * x) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  set w := π * x with hw
  have hw0 : w ≠ 0 := mul_ne_zero hπ0 hx
  have key : ∀ a ∈ Algebra.adjoin (ZMod p) {π}, ℓ (a * w) = 0 := by
    intro a ha
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨n, rfl⟩ := Submonoid.mem_closure_singleton.mp ha
      rw [hw, ← mul_assoc, ← pow_succ]
      exact hcon (n + 1) (by omega)
    | zero => simp
    | add a b _ _ ha hb => rw [add_mul, map_add, ha, hb, add_zero]
    | smul r a _ ha => rw [smul_mul_assoc, map_smul, ha, smul_zero]
  have h1 := key w⁻¹ (by rw [hπ]; exact Algebra.mem_top)
  rw [inv_mul_cancel₀ hw0] at h1
  exact hℓ h1

/-- If `c` generates `F` as a `ZMod p`-algebra and `c ≠ β`, then some `ZMod p`-linear
functional `ℓ` gives every non-zero `x` a `j ≥ 1` with `ℓ ((c - β) ^ j * x) ≠ 0`. -/
lemma exists_dual_pos_apply_ne_zero (β : ZMod p) {c : F}
    (hc : Algebra.adjoin (ZMod p) {c} = ⊤) (hcb : c ≠ algebraMap (ZMod p) F β) :
    ∃ ℓ : Module.Dual (ZMod p) F, ∀ x : F, x ≠ 0 →
      ∃ j, 1 ≤ j ∧ ℓ ((c - algebraMap (ZMod p) F β) ^ j * x) ≠ 0 := by
  set π := c - algebraMap (ZMod p) F β with hπdef
  have hπ0 : π ≠ 0 := sub_ne_zero.mpr hcb
  have hπ : Algebra.adjoin (ZMod p) {π} = ⊤ := by
    rw [eq_top_iff, ← hc]
    refine Algebra.adjoin_le (Set.singleton_subset_iff.mpr ?_)
    have hcπ : c = π + algebraMap (ZMod p) F β := by rw [hπdef, sub_add_cancel]
    rw [hcπ]
    exact Subalgebra.add_mem _ (Algebra.subset_adjoin rfl) (Subalgebra.algebraMap_mem _ _)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual (ZMod p) F, ℓ 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact one_ne_zero ((Module.forall_dual_apply_eq_zero_iff (ZMod p) (1 : F)).mp h)
  exact ⟨ℓ, fun x hx => exists_pos_apply_ne_zero hπ hπ0 ℓ hℓ hx⟩

end Field

end TruthMines.Combinatorics.LinearEquationColorings
