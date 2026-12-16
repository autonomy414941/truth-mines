import TruthMines.LonelyRunnerQuasirandomSidon.FourierBias
import Mathlib.FieldTheory.Finite.GaloisField

set_option autoImplicit false

/-!
# Dense Quasirandom Sidon (`B₂`) Speed Sets via Singer Difference Sets

**Open Problem 10** of Perarnau and Serra (*Computer Science Review* 58, 2025, §11;
`arXiv:2409.20160`) asks whether Czerwiński's random-runner theorem (`ML(V) ≥ 1/2 - ε`)
holds for Chung–Graham quasirandom sets and, in particular, for **Sidon (`B₂`) sets**
(`a + b = c + d ⇒ {a, b} = {c, d}`).

This module negatively resolves the Sidon question in the dense Fourier-quasirandom regime:

1. Every planar (`λ = 1`) cyclic difference set `V ⊆ {1, …, N - 1}` modulo `N` is an integer
   Sidon (`B₂`) set (`IsPlanarDifferenceSetMod.isSidonFinset`) whose nontrivial `ℤ/Nℤ`-Fourier
   sums all have exact modulus `√(|V| - 1)` (`IsPlanarDifferenceSetMod.norm_fourierSumMod_eq`,
   `IsPlanarDifferenceSetMod.fourierBiasMod_eq`).
2. Using `GaloisField p 3` (`GF(p³)`), for every prime `p` we unconditionally construct a Singer
   planar difference set `V_p ⊆ {1, …, p² + p}` of size `|V_p| = p + 1` modulo `N = p² + p + 1`
   (`exists_singer_planarDifferenceSetMod`).
3. Combining (1)–(2) with `maxLoneliness_le_six_sqrt_fourierBiasMod` produces arbitrarily large
   Sidon (`B₂`) speed sets `V_p` of size `p + 1` with `B(V_p; p² + p + 1) = √p = o(|V_p|)` and
   `ML(V_p) ≤ 6 * √(√p / (p + 1)) < 6 / √(√p) → 0`
   (`exists_quasirandom_sidon_maxLoneliness_le`,
   `exists_quasirandom_sidon_tuple_maxLonelinessAtMost`).
-/

namespace TruthMines.LonelyRunnerQuasirandomSidon

open scoped BigOperators
open TruthMines.LonelyRunnerSpectralGap

/-! ### Sidon (`B₂`) sets and planar cyclic difference sets -/

/-- A finite subset `V ⊆ ℕ` is a **Sidon set** (`B₂`-set) if all pairwise sums of elements of `V`
are distinct up to ordering: `a + b = c + d` implies `{a, b} = {c, d}`. -/
def IsSidonFinset (V : Finset ℕ) : Prop :=
  ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, ∀ d ∈ V,
    a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- A subset `V ⊆ {1, …, N - 1}` is a planar (`λ = 1`) cyclic difference set modulo `N` if
`2 ≤ N`, `V ⊆ Finset.Ico 1 N`, and for every nonzero residue `r ∈ {1, …, N - 1}` there is a
unique `y ∈ V` with `(y + r) % N ∈ V`. -/
def IsPlanarDifferenceSetMod (V : Finset ℕ) (N : ℕ) : Prop :=
  2 ≤ N ∧ V ⊆ Finset.Ico 1 N ∧
    ∀ r ∈ Finset.Ico 1 N, (V.filter (fun y ↦ (y + r) % N ∈ V)).card = 1

lemma IsPlanarDifferenceSetMod.nonempty {V : Finset ℕ} {N : ℕ}
    (h : IsPlanarDifferenceSetMod V N) : V.Nonempty := by
  have h1 : 1 ∈ Finset.Ico 1 N := Finset.mem_Ico.mpr ⟨le_refl 1, h.1⟩
  have hcard := h.2.2 1 h1
  rcases Finset.card_eq_one.mp hcard with ⟨y, hy⟩
  have hy_mem : y ∈ V.filter (fun z ↦ (z + 1) % N ∈ V) := by rw [hy]; exact Finset.mem_singleton_self y
  exact ⟨y, (Finset.mem_filter.mp hy_mem).1⟩

/-- Every planar cyclic difference set `V ⊆ {1, …, N - 1}` modulo `N` is an integer Sidon (`B₂`)
set. -/
theorem IsPlanarDifferenceSetMod.isSidonFinset {V : Finset ℕ} {N : ℕ}
    (h : IsPlanarDifferenceSetMod V N) : IsSidonFinset V := by
  intro a ha b hb c hc d hd habcd
  rcases lt_trichotomy a c with hac | rfl | hca
  · right
    have haN : a < N := (Finset.mem_Ico.mp (h.2.1 ha)).2
    have hbN : b < N := (Finset.mem_Ico.mp (h.2.1 hb)).2
    have hcN : c < N := (Finset.mem_Ico.mp (h.2.1 hc)).2
    have hdN : d < N := (Finset.mem_Ico.mp (h.2.1 hd)).2
    let r : ℕ := c - a
    have hr_mem : r ∈ Finset.Ico 1 N := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have ha_filt : a ∈ V.filter (fun y ↦ (y + r) % N ∈ V) := by
      refine Finset.mem_filter.mpr ⟨ha, ?_⟩
      have har : a + r = c := by omega
      rw [har, Nat.mod_eq_of_lt hcN]
      exact hc
    have hd_filt : d ∈ V.filter (fun y ↦ (y + r) % N ∈ V) := by
      refine Finset.mem_filter.mpr ⟨hd, ?_⟩
      have hdr : d + r = b := by omega
      rw [hdr, Nat.mod_eq_of_lt hbN]
      exact hb
    have hcard : (V.filter (fun y ↦ (y + r) % N ∈ V)).card ≤ 1 := le_of_eq (h.2.2 r hr_mem)
    have had : a = d := Finset.card_le_one.mp hcard a ha_filt d hd_filt
    exact ⟨had, by omega⟩
  · left
    exact ⟨rfl, by omega⟩
  · right
    have haN : a < N := (Finset.mem_Ico.mp (h.2.1 ha)).2
    have hbN : b < N := (Finset.mem_Ico.mp (h.2.1 hb)).2
    have hcN : c < N := (Finset.mem_Ico.mp (h.2.1 hc)).2
    have hdN : d < N := (Finset.mem_Ico.mp (h.2.1 hd)).2
    let r : ℕ := a - c
    have hr_mem : r ∈ Finset.Ico 1 N := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hc_filt : c ∈ V.filter (fun y ↦ (y + r) % N ∈ V) := by
      refine Finset.mem_filter.mpr ⟨hc, ?_⟩
      have hcr : c + r = a := by omega
      rw [hcr, Nat.mod_eq_of_lt haN]
      exact ha
    have hb_filt : b ∈ V.filter (fun y ↦ (y + r) % N ∈ V) := by
      refine Finset.mem_filter.mpr ⟨hb, ?_⟩
      have hbr : b + r = d := by omega
      rw [hbr, Nat.mod_eq_of_lt hdN]
      exact hd
    have hcard : (V.filter (fun y ↦ (y + r) % N ∈ V)).card ≤ 1 := le_of_eq (h.2.2 r hr_mem)
    have hcb : c = b := Finset.card_le_one.mp hcard c hc_filt b hb_filt
    exact ⟨by omega, hcb.symm⟩

/-! ### Exact `ℤ/Nℤ` Fourier spectrum of planar difference sets -/

private lemma mod_sub_mem_Ico_of_ne {N x y : ℕ} (hx : x < N) (hy : y < N) (hxy : x ≠ y) :
    (x + N - y) % N ∈ Finset.Ico 1 N := by
  by_cases hlt : y < x
  · have heq : x + N - y = N + (x - y) := by omega
    rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  · have hlt' : x < y := by omega
    have hltN : x + N - y < N := by omega
    rw [Nat.mod_eq_of_lt hltN]
    exact Finset.mem_Ico.mpr ⟨by omega, hltN⟩

private lemma add_mod_sub_mod_eq {N x y : ℕ} (hx : x < N) (hy : y < N) :
    (y + (x + N - y) % N) % N = x := by
  by_cases hlt : y ≤ x
  · have heq : x + N - y = N + (x - y) := by omega
    have hmod : (x + N - y) % N = x - y := by
      rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hyx : y + (x - y) = x := by omega
    rw [hmod, hyx, Nat.mod_eq_of_lt hx]
  · have hltN : x + N - y < N := by omega
    have hmod : (x + N - y) % N = x + N - y := Nat.mod_eq_of_lt hltN
    have hyx : y + (x + N - y) = N + x := by omega
    rw [hmod, hyx, Nat.add_mod_left, Nat.mod_eq_of_lt hx]

private lemma mod_add_ne_self_of_mem_Ico {N y r : ℕ} (hy : y < N) (hr : r ∈ Finset.Ico 1 N) :
    (y + r) % N ≠ y := by
  have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
  have hrN : r < N := (Finset.mem_Ico.mp hr).2
  by_cases hlt : y + r < N
  · rw [Nat.mod_eq_of_lt hlt]
    omega
  · have heq : y + r = N + (y + r - N) := by omega
    rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega

private lemma mod_sub_of_add_mod {N y r : ℕ} (hy : y < N) (hr : r ∈ Finset.Ico 1 N) :
    ((y + r) % N + N - y) % N = r := by
  have hrN : r < N := (Finset.mem_Ico.mp hr).2
  by_cases hlt : y + r < N
  · have hmod : (y + r) % N = y + r := Nat.mod_eq_of_lt hlt
    have heq : y + r + N - y = N + r := by omega
    rw [hmod, heq, Nat.add_mod_left, Nat.mod_eq_of_lt hrN]
  · have heq : y + r = N + (y + r - N) := by omega
    have hmod : (y + r) % N = y + r - N := by
      conv_lhs => rw [heq]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have heq2 : y + r - N + N - y = r := by omega
    rw [hmod, heq2, Nat.mod_eq_of_lt hrN]

/-- Every nontrivial `ℤ/Nℤ`-Fourier sum of a planar cyclic difference set `V` modulo `N` has
exact norm `√(|V| - 1)`. -/
theorem IsPlanarDifferenceSetMod.norm_fourierSumMod_eq {V : Finset ℕ} {N j : ℕ}
    (h : IsPlanarDifferenceSetMod V N) (hj : j ∈ Finset.Ico 1 N) :
    ‖fourierSumMod V N j‖ = Real.sqrt ((V.card : ℝ) - 1) := by
  have hN : 2 ≤ N := h.1
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hV_ne : V.Nonempty := h.nonempty
  have hV_card_pos : 1 ≤ V.card := Finset.card_pos.mpr hV_ne
  have hprod : fourierSumMod V N j * (starRingEnd ℂ) (fourierSumMod V N j) =
      ((V.card : ℂ) - 1) := by
    unfold fourierSumMod
    rw [map_sum, Finset.sum_mul]
    have hinner : ∀ x ∈ V,
        expChar (((j * x : ℕ) : ℝ) / (N : ℝ)) *
          (∑ y ∈ V, (starRingEnd ℂ) (expChar (((j * y : ℕ) : ℝ) / (N : ℝ)))) =
        ∑ y ∈ V, expChar ((j : ℝ) * ((x : ℝ) - (y : ℝ)) / (N : ℝ)) := by
      intro x _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [star_expChar, ← expChar_add]
      congr 1
      push_cast
      ring
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_product']
    let P := V ×ˢ V
    let D := P.filter (fun q : ℕ × ℕ ↦ q.1 = q.2)
    let O := P.filter (fun q : ℕ × ℕ ↦ q.1 ≠ q.2)
    have hsplit : ∑ q ∈ P, expChar ((j : ℝ) * ((q.1 : ℝ) - (q.2 : ℝ)) / (N : ℝ)) =
        (∑ q ∈ D, expChar ((j : ℝ) * ((q.1 : ℝ) - (q.2 : ℝ)) / (N : ℝ))) +
        (∑ q ∈ O, expChar ((j : ℝ) * ((q.1 : ℝ) - (q.2 : ℝ)) / (N : ℝ))) := by
      dsimp [D, O]
      exact (Finset.sum_filter_add_sum_filter_not P (fun q : ℕ × ℕ ↦ q.1 = q.2) _).symm
    rw [hsplit]
    have hdiag : ∑ q ∈ D, expChar ((j : ℝ) * ((q.1 : ℝ) - (q.2 : ℝ)) / (N : ℝ)) =
        (V.card : ℂ) := by
      have hD_term : ∀ q ∈ D, expChar ((j : ℝ) * ((q.1 : ℝ) - (q.2 : ℝ)) / (N : ℝ)) = 1 := by
        intro q hq
        have heq : q.1 = q.2 := (Finset.mem_filter.mp hq).2
        rw [heq, sub_self, mul_zero, zero_div, expChar_zero]
      rw [Finset.sum_congr rfl hD_term, Finset.sum_const, nsmul_one]
      have hcardD : D.card = V.card := by
        symm
        refine Finset.card_bij (fun x _ ↦ (x, x)) ?_ ?_ ?_
        · intro x hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hx⟩, rfl⟩
        · intro x₁ _ x₂ _ h12
          exact (Prod.mk.inj h12).1
        · intro q hq
          rcases Finset.mem_filter.mp hq with ⟨hqP, hqeq⟩
          exact ⟨q.1, (Finset.mem_product.mp hqP).1, Prod.ext rfl hqeq⟩
      rw [hcardD]
    have hoff : ∑ q ∈ O, expChar ((j : ℝ) * ((q.1 : ℝ) - (q.2 : ℝ)) / (N : ℝ)) =
        ∑ r ∈ Finset.Ico 1 N, expChar ((j : ℝ) * (r : ℝ) / (N : ℝ)) := by
      refine Finset.sum_bij (fun q _ ↦ (q.1 + N - q.2) % N) ?_ ?_ ?_ ?_
      · intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hqP, hne⟩
        rcases Finset.mem_product.mp hqP with ⟨hq1, hq2⟩
        exact mod_sub_mem_Ico_of_ne
          (Finset.mem_Ico.mp (h.2.1 hq1)).2
          (Finset.mem_Ico.mp (h.2.1 hq2)).2 hne
      · intro q₁ hq₁ q₂ hq₂ hmod
        rcases Finset.mem_filter.mp hq₁ with ⟨hq₁P, hne₁⟩
        rcases Finset.mem_product.mp hq₁P with ⟨hq₁1, hq₁2⟩
        rcases Finset.mem_filter.mp hq₂ with ⟨hq₂P, _⟩
        rcases Finset.mem_product.mp hq₂P with ⟨hq₂1, hq₂2⟩
        have hx₁N : q₁.1 < N := (Finset.mem_Ico.mp (h.2.1 hq₁1)).2
        have hy₁N : q₁.2 < N := (Finset.mem_Ico.mp (h.2.1 hq₁2)).2
        have hx₂N : q₂.1 < N := (Finset.mem_Ico.mp (h.2.1 hq₂1)).2
        have hy₂N : q₂.2 < N := (Finset.mem_Ico.mp (h.2.1 hq₂2)).2
        let r := (q₁.1 + N - q₁.2) % N
        have hr_mem : r ∈ Finset.Ico 1 N := mod_sub_mem_Ico_of_ne hx₁N hy₁N hne₁
        have hf₁ : q₁.2 ∈ V.filter (fun y ↦ (y + r) % N ∈ V) := by
          refine Finset.mem_filter.mpr ⟨hq₁2, ?_⟩
          dsimp [r]
          rw [add_mod_sub_mod_eq hx₁N hy₁N]
          exact hq₁1
        have hf₂ : q₂.2 ∈ V.filter (fun y ↦ (y + r) % N ∈ V) := by
          refine Finset.mem_filter.mpr ⟨hq₂2, ?_⟩
          dsimp [r]
          rw [hmod, add_mod_sub_mod_eq hx₂N hy₂N]
          exact hq₂1
        have hcard1 : (V.filter (fun y ↦ (y + r) % N ∈ V)).card ≤ 1 :=
          le_of_eq (h.2.2 r hr_mem)
        have hy_eq : q₁.2 = q₂.2 := Finset.card_le_one.mp hcard1 q₁.2 hf₁ q₂.2 hf₂
        have hx_eq : q₁.1 = q₂.1 := by
          have h1 := add_mod_sub_mod_eq hx₁N hy₁N
          have h2 := add_mod_sub_mod_eq hx₂N hy₂N
          rw [← h1, hmod, hy_eq, h2]
        exact Prod.ext hx_eq hy_eq
      · intro r hr
        rcases Finset.card_eq_one.mp (h.2.2 r hr) with ⟨y, hy_sing⟩
        have hy_mem : y ∈ V.filter (fun z ↦ (z + r) % N ∈ V) := by
          rw [hy_sing]; exact Finset.mem_singleton_self y
        rcases Finset.mem_filter.mp hy_mem with ⟨hyV, hxrV⟩
        have hyN : y < N := (Finset.mem_Ico.mp (h.2.1 hyV)).2
        refine ⟨((y + r) % N, y), ?_, mod_sub_of_add_mod hyN hr⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hxrV, hyV⟩, mod_add_ne_self_of_mem_Ico hyN hr⟩
      · intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hqP, hne⟩
        rcases Finset.mem_product.mp hqP with ⟨hq1, hq2⟩
        have hxN : q.1 < N := (Finset.mem_Ico.mp (h.2.1 hq1)).2
        have hyN : q.2 < N := (Finset.mem_Ico.mp (h.2.1 hq2)).2
        by_cases hlt : q.2 < q.1
        · have heq : (q.1 + N - q.2) % N = q.1 - q.2 := by
            have h1 : q.1 + N - q.2 = N + (q.1 - q.2) := by omega
            rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [heq, Nat.cast_sub (le_of_lt hlt)]
        · have hlt' : q.1 < q.2 := by omega
          have heq : (q.1 + N - q.2) % N = q.1 + N - q.2 :=
            Nat.mod_eq_of_lt (by omega)
          rw [heq]
          have hcast : ((q.1 + N - q.2 : ℕ) : ℝ) = (q.1 : ℝ) + (N : ℝ) - (q.2 : ℝ) := by
            have hle : q.2 ≤ q.1 + N := by omega
            rw [Nat.cast_sub hle, Nat.cast_add]
          rw [hcast]
          let z : ℤ := -(j : ℤ)
          have harg : (j : ℝ) * ((q.1 : ℝ) - (q.2 : ℝ)) / (N : ℝ) =
              (j : ℝ) * ((q.1 : ℝ) + (N : ℝ) - (q.2 : ℝ)) / (N : ℝ) + (z : ℝ) := by
            dsimp [z]
            push_cast
            field_simp [hN_ne]
            ring
          rw [harg, expChar_add_int]
    have hsum_Ico : ∑ r ∈ Finset.Ico 1 N, expChar ((j : ℝ) * (r : ℝ) / (N : ℝ)) = -1 := by
      have hrange : Finset.range N = insert 0 (Finset.Ico 1 N) := by
        ext r
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        omega
      have h0_not : (0 : ℕ) ∉ Finset.Ico 1 N := by simp
      have hfull := sum_range_expChar_div (by omega : 1 ≤ N) (j : ℤ)
      have hndvd : ¬ ((N : ℤ) ∣ (j : ℤ)) := by
        have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
        have hjN : j < N := (Finset.mem_Ico.mp hj).2
        intro hdvd
        have hnat : N ∣ j := Int.ofNat_dvd.mp hdvd
        have := Nat.le_of_dvd (by omega) hnat
        omega
      simp only [hndvd, ↓reduceIte] at hfull
      have hcomm : ∑ r ∈ Finset.range N, expChar ((r : ℝ) * ((j : ℤ) : ℝ) / (N : ℝ)) =
          ∑ r ∈ Finset.range N, expChar ((j : ℝ) * (r : ℝ) / (N : ℝ)) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        push_cast
        ring_nf
      rw [hcomm, hrange, Finset.sum_insert h0_not] at hfull
      simp only [Nat.cast_zero, mul_zero, zero_div, expChar_zero] at hfull
      exact eq_neg_of_add_eq_zero_right hfull
    rw [hdiag, hoff, hsum_Ico]
    ring
  have hsq : ‖fourierSumMod V N j‖ ^ 2 = (V.card : ℝ) - 1 := by
    rw [norm_sq_eq_re_mul_star, hprod]
    simp
  have hnn : 0 ≤ (V.card : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hV_card_pos
    linarith
  have hsqrt := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _)] at hsqrt

/-- The nontrivial `ℤ/Nℤ`-Fourier bias of a planar cyclic difference set `V` modulo `N` is
`√(|V| - 1)`. -/
theorem IsPlanarDifferenceSetMod.fourierBiasMod_eq {V : Finset ℕ} {N : ℕ}
    (h : IsPlanarDifferenceSetMod V N) :
    fourierBiasMod V N = Real.sqrt ((V.card : ℝ) - 1) := by
  have hN : 2 ≤ N := h.1
  have h1 : 1 ∈ Finset.Ico 1 N := Finset.mem_Ico.mpr ⟨le_refl 1, hN⟩
  refine le_antisymm ?_ ?_
  · unfold fourierBiasMod
    split_ifs
    refine Finset.sup'_le _ _ fun j hj ↦ ?_
    rw [h.norm_fourierSumMod_eq hj]
  · have hle := norm_fourierSumMod_le_fourierBiasMod (V := V) h1
    rwa [h.norm_fourierSumMod_eq h1] at hle

/-- Quantitative maximum-loneliness upper bound for any planar cyclic difference set `V` modulo
`N`: `ML(V) ≤ 6 * √(√(|V| - 1) / |V|)`. -/
theorem IsPlanarDifferenceSetMod.maxLoneliness_le {V : Finset ℕ} {N : ℕ}
    (h : IsPlanarDifferenceSetMod V N) (t : ℝ) :
    ∃ v ∈ V, distInt (t * (v : ℝ)) ≤
      6 * Real.sqrt (Real.sqrt ((V.card : ℝ) - 1) / (V.card : ℝ)) := by
  rcases maxLoneliness_le_six_sqrt_fourierBiasMod h.1 h.2.1 h.nonempty t with ⟨v, hv, hdist⟩
  rw [h.fourierBiasMod_eq] at hdist
  exact ⟨v, hv, hdist⟩

/-! ### Unconditional Singer planar difference sets over `GF(p³)` -/

/-- **Unconditional Singer Difference-Set Theorem (Planar `PG(2, p)` Case)**:
for every prime `p`, there exists a subset `V ⊆ {1, …, p² + p}` of cardinality `|V| = p + 1`
which is a planar (`λ = 1`) cyclic difference set modulo `N = p² + p + 1`. -/
theorem exists_singer_planarDifferenceSetMod (p : ℕ) (hp : p.Prime) :
    ∃ V : Finset ℕ, V.card = p + 1 ∧ IsPlanarDifferenceSetMod V (p ^ 2 + p + 1) := by
  have : Fact p.Prime := ⟨hp⟩
  classical
  let K := GaloisField p 3
  cases nonempty_fintype K
  have hp2 : 2 ≤ p := hp.two_le
  let N : ℕ := p ^ 2 + p + 1
  have hN2 : 2 ≤ N := by dsimp [N]; nlinarith
  have hcardK : Fintype.card K = p ^ 3 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p 3 (by norm_num)
  have hZcard : Fintype.card (ZMod p) = p := ZMod.card p
  have hfact_add : (p - 1) * N + 1 = p ^ 3 := by
    zify [show 1 ≤ p by omega]
    dsimp [N]
    ring
  have hfact : (p - 1) * N = p ^ 3 - 1 := by omega
  have hM_pos : 0 < (p - 1) * N := by
    have : 1 ≤ p - 1 := by omega
    exact Nat.mul_pos (by omega) (by omega)
  rcases IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ) with ⟨g, hg_ord⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_units, hcardK, ← hfact] at hg_ord
  let gK : K := (g : K)
  have hgK_ne : gK ≠ 0 := Units.ne_zero g
  have hg_pow_eq_one : ∀ m : ℕ, gK ^ m = 1 ↔ (p - 1) * N ∣ m := by
    intro m
    have hunit : gK ^ m = 1 ↔ g ^ m = 1 := by
      constructor
      · intro hm
        apply Units.ext
        simpa [gK, Units.val_pow_eq_pow_val] using hm
      · intro hm
        have := congrArg (fun u : Kˣ ↦ (u : K)) hm
        simpa [gK, Units.val_pow_eq_pow_val] using this
    rw [hunit, ← hg_ord, orderOf_dvd_iff_pow_eq_one]
  have hgK_inj : ∀ {m₁ m₂ : ℕ}, m₁ < (p - 1) * N → m₂ < (p - 1) * N →
      gK ^ m₁ = gK ^ m₂ → m₁ = m₂ := by
    intro m₁ m₂ hm₁ hm₂ heq
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · exfalso
      have hsplit : m₂ = m₁ + (m₂ - m₁) := by omega
      rw [hsplit, pow_add] at heq
      have h1 : gK ^ (m₂ - m₁) = 1 := by
        apply mul_left_cancel₀ (pow_ne_zero m₁ hgK_ne)
        rw [mul_one]
        exact heq.symm
      have hdvd := (hg_pow_eq_one (m₂ - m₁)).mp h1
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    · rfl
    · exfalso
      have hsplit : m₁ = m₂ + (m₁ - m₂) := by omega
      rw [hsplit, pow_add] at heq
      have h1 : gK ^ (m₁ - m₂) = 1 := by
        apply mul_left_cancel₀ (pow_ne_zero m₂ hgK_ne)
        rw [mul_one]
        exact heq
      have hdvd := (hg_pow_eq_one (m₁ - m₂)).mp h1
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
  have huniv_erase :
      (Finset.range ((p - 1) * N)).image (fun m ↦ gK ^ m) =
        (Finset.univ : Finset K).erase 0 := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      rcases Finset.mem_image.mp hz with ⟨m, _, rfl⟩
      exact Finset.mem_erase.mpr ⟨pow_ne_zero m hgK_ne, Finset.mem_univ _⟩
    · rw [Finset.card_image_of_injOn, Finset.card_range,
        Finset.card_erase_of_mem (Finset.mem_univ (0 : K)), Finset.card_univ, hcardK, hfact]
      intro m₁ hm₁ m₂ hm₂ heq
      exact hgK_inj (Finset.mem_range.mp hm₁) (Finset.mem_range.mp hm₂) heq
  have hex_pow : ∀ z : K, z ≠ 0 → ∃ m < (p - 1) * N, gK ^ m = z := by
    intro z hz
    have hmem : z ∈ (Finset.univ : Finset K).erase 0 :=
      Finset.mem_erase.mpr ⟨hz, Finset.mem_univ z⟩
    rw [← huniv_erase] at hmem
    rcases Finset.mem_image.mp hmem with ⟨m, hm, rfl⟩
    exact ⟨m, Finset.mem_range.mp hm, rfl⟩
  let φ : ZMod p →+* K := algebraMap (ZMod p) K
  have hφ_inj : Function.Injective φ := RingHom.injective φ
  -- Characterize non-base-field powers `gK ^ r ∉ range φ` for `1 ≤ r < N`
  have hgK_pow_not_range : ∀ {r : ℕ}, 1 ≤ r → r < N → ∀ u : ZMod p, φ u ≠ gK ^ r := by
    intro r hr1 hrN u hu
    have hu_ne : u ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hu
      exact pow_ne_zero r hgK_ne hu.symm
    have hpow1 : (gK ^ r) ^ (p - 1) = 1 := by
      rw [← hu, ← map_pow, ZMod.pow_card_sub_one_eq_one hu_ne, map_one]
    rw [← pow_mul] at hpow1
    have hdvd : (p - 1) * N ∣ r * (p - 1) := (hg_pow_eq_one (r * (p - 1))).mp hpow1
    rcases hdvd with ⟨k, hk⟩
    have hmul : (p - 1) * r = (p - 1) * (N * k) := by
      calc
        (p - 1) * r = r * (p - 1) := mul_comm _ _
        _ = (p - 1) * N * k := hk
        _ = (p - 1) * (N * k) := mul_assoc _ _ _
    have hr_eq : r = N * k := Nat.eq_of_mul_eq_mul_left (by omega : 0 < p - 1) hmul
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have : k = 0 := by omega
      rw [this, mul_zero] at hr_eq
      omega
    have : N ≤ N * k := Nat.le_mul_of_pos_right N hk_pos
    omega
  -- Define `Ψ(c, a, b) = φ c + φ a * gK + φ b * gK²` and prove bijectivity
  let Ψ : ZMod p × ZMod p × ZMod p → K :=
    fun q ↦ φ q.1 + φ q.2.1 * gK + φ q.2.2 * gK ^ 2
  have hΨ_inj : Function.Injective Ψ := by
    intro q₁ q₂ hq
    dsimp [Ψ] at hq
    let dc : ZMod p := q₁.1 - q₂.1
    let da : ZMod p := q₁.2.1 - q₂.2.1
    let db : ZMod p := q₁.2.2 - q₂.2.2
    have hrel : φ dc + φ da * gK + φ db * gK ^ 2 = 0 := by
      dsimp [dc, da, db]
      simp only [map_sub]
      linear_combination hq
    have hdb0 : db = 0 := by
      by_contra hdb_ne
      let u₀ : ZMod p := -(db⁻¹ * dc)
      let w₀ : ZMod p := -(db⁻¹ * da)
      have hg2 : gK ^ 2 = φ u₀ + φ w₀ * gK := by
        have hinv : φ db⁻¹ * φ db = 1 := by
          rw [← map_mul, inv_mul_cancel₀ hdb_ne, map_one]
        have hmul := congrArg (fun x : K ↦ φ db⁻¹ * x) hrel
        simp only [mul_zero] at hmul
        dsimp [u₀, w₀]
        simp only [map_neg, map_mul]
        linear_combination hmul - gK ^ 2 * hinv
      have hspan : ∀ m : ℕ, ∃ u w : ZMod p, gK ^ m = φ u + φ w * gK := by
        intro m
        induction m with
        | zero =>
          refine ⟨1, 0, ?_⟩
          simp
        | succ m ih =>
          rcases ih with ⟨u, w, hm⟩
          refine ⟨w * u₀, u + w * w₀, ?_⟩
          rw [pow_succ, hm]
          calc
            (φ u + φ w * gK) * gK = φ u * gK + φ w * gK ^ 2 := by ring
            _ = φ u * gK + φ w * (φ u₀ + φ w₀ * gK) := by rw [hg2]
            _ = φ (w * u₀) + φ (u + w * w₀) * gK := by
              simp only [map_add, map_mul]
              ring
      let S₂ : Finset K :=
        (Finset.univ ×ˢ Finset.univ).image (fun r : ZMod p × ZMod p ↦ φ r.1 + φ r.2 * gK)
      have huniv_sub : (Finset.univ : Finset K) ⊆ S₂ := by
        intro z _
        by_cases hz : z = 0
        · subst hz
          refine Finset.mem_image.mpr ⟨(0, 0), Finset.mem_univ _, ?_⟩
          simp
        · rcases hex_pow z hz with ⟨m, _, rfl⟩
          rcases hspan m with ⟨u, w, huw⟩
          exact Finset.mem_image.mpr ⟨(u, w), Finset.mem_univ _, huw.symm⟩
      have hcard_le : Fintype.card K ≤ p ^ 2 := by
        calc
          Fintype.card K = (Finset.univ : Finset K).card := Finset.card_univ.symm
          _ ≤ S₂.card := Finset.card_le_card huniv_sub
          _ ≤ (Finset.univ ×ˢ Finset.univ : Finset (ZMod p × ZMod p)).card :=
            Finset.card_image_le
          _ = p ^ 2 := by
            rw [Finset.card_product, Finset.card_univ, hZcard]
            ring
      rw [hcardK] at hcard_le
      have hp3_gt : p ^ 2 < p ^ 3 := by nlinarith
      omega
    rw [hdb0, map_zero, zero_mul, add_zero] at hrel
    have hda0 : da = 0 := by
      by_contra hda_ne
      have hinv : φ da⁻¹ * φ da = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hda_ne, map_one]
      have hg1 : φ (-(da⁻¹ * dc)) = gK ^ 1 := by
        have hmul := congrArg (fun x : K ↦ φ da⁻¹ * x) hrel
        simp only [mul_zero, map_neg, map_mul, pow_one] at *
        linear_combination gK * hinv - hmul
      exact hgK_pow_not_range (le_refl 1) (by omega) (-(da⁻¹ * dc)) hg1
    rw [hda0, map_zero, zero_mul, add_zero] at hrel
    have hdc0 : dc = 0 := hφ_inj (by simpa using hrel)
    have hc_eq : q₁.1 = q₂.1 := sub_eq_zero.mp hdc0
    have ha_eq : q₁.2.1 = q₂.2.1 := sub_eq_zero.mp hda0
    have hb_eq : q₁.2.2 = q₂.2.2 := sub_eq_zero.mp hdb0
    exact Prod.ext hc_eq (Prod.ext ha_eq hb_eq)
  have hΨ_surj : Function.Surjective Ψ := by
    have huniv_Ψ : (Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).image Ψ = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_image_of_injective _ hΨ_inj, Finset.card_univ, Finset.card_univ, hcardK]
      simp only [Fintype.card_prod, hZcard]
      exact le_of_eq (by ring)
    intro z
    have hz : z ∈ (Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).image Ψ := by
      rw [huniv_Ψ]; exact Finset.mem_univ z
    rcases Finset.mem_image.mp hz with ⟨q, _, rfl⟩
    exact ⟨q, rfl⟩
  -- Define the `GF(p)`-hyperplane `H₁ = {Ψ(0, a, b) | a, b ∈ ZMod p}` (`1 ∉ H₁`, `|H₁| = p²`)
  let H₁ : Finset K :=
    (Finset.univ ×ˢ Finset.univ).image (fun r : ZMod p × ZMod p ↦ Ψ (0, r.1, r.2))
  have hH₁_card : H₁.card = p ^ 2 := by
    dsimp [H₁]
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_univ, Fintype.card_prod, hZcard]
      ring
    · intro r₁ r₂ hr
      have hq := hΨ_inj hr
      exact Prod.ext (Prod.mk.inj (Prod.mk.inj hq).2).1 (Prod.mk.inj (Prod.mk.inj hq).2).2
  have hmem_H₁_iff : ∀ c a b : ZMod p, Ψ (c, a, b) ∈ H₁ ↔ c = 0 := by
    intro c a b
    constructor
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨r, _, hr⟩
      exact (Prod.mk.inj (hΨ_inj hr.symm)).1
    · intro hc
      subst hc
      exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_univ _, rfl⟩
  have h0_mem_H₁ : (0 : K) ∈ H₁ := by
    have h0 : (0 : K) = Ψ (0, 0, 0) := by dsimp [Ψ]; simp
    rw [h0]
    exact (hmem_H₁_iff 0 0 0).mpr rfl
  have h1_not_H₁ : (1 : K) ∉ H₁ := by
    have h1 : (1 : K) = Ψ (1, 0, 0) := by dsimp [Ψ]; simp
    rw [h1, hmem_H₁_iff]
    exact one_ne_zero
  have hgK_mem_H₁ : gK ∈ H₁ := by
    have hg1 : gK = Ψ (0, 1, 0) := by dsimp [Ψ]; simp
    rw [hg1]
    exact (hmem_H₁_iff 0 1 0).mpr rfl
  have hH₁_add : ∀ {z₁ z₂ : K}, z₁ ∈ H₁ → z₂ ∈ H₁ → z₁ + z₂ ∈ H₁ := by
    intro z₁ z₂ hz₁ hz₂
    rcases Finset.mem_image.mp hz₁ with ⟨r₁, _, rfl⟩
    rcases Finset.mem_image.mp hz₂ with ⟨r₂, _, rfl⟩
    have hsum : Ψ (0, r₁.1, r₁.2) + Ψ (0, r₂.1, r₂.2) =
        Ψ (0, r₁.1 + r₂.1, r₁.2 + r₂.2) := by
      dsimp [Ψ]; simp only [map_zero, map_add]; ring
    rw [hsum]
    exact (hmem_H₁_iff 0 _ _).mpr rfl
  have hH₁_smul : ∀ (u : ZMod p) {z : K}, z ∈ H₁ → φ u * z ∈ H₁ := by
    intro u z hz
    rcases Finset.mem_image.mp hz with ⟨r, _, rfl⟩
    have hmul : φ u * Ψ (0, r.1, r.2) = Ψ (0, u * r.1, u * r.2) := by
      dsimp [Ψ]; simp only [map_zero, map_mul]; ring
    rw [hmul]
    exact (hmem_H₁_iff 0 _ _).mpr rfl
  -- Identify `{(gK ^ N) ^ j | 0 ≤ j < p - 1}` with nonzero scalars `φ(ZMod p \ {0})`
  have hgN_in_base : ∀ j : ℕ, ∃ u : ZMod p, u ≠ 0 ∧ (gK ^ N) ^ j = φ u := by
    let A : Finset K := ((Finset.univ : Finset (ZMod p)).erase 0).image φ
    let B : Finset K := (Finset.range (p - 1)).image (fun k ↦ (gK ^ N) ^ k)
    have hAB_sub : A ⊆ B := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨u, hu_mem, rfl⟩
      have hu_ne : u ≠ 0 := (Finset.mem_erase.mp hu_mem).1
      have hφu_ne : φ u ≠ 0 := fun h0 ↦ hu_ne (hφ_inj (by simpa using h0))
      rcases hex_pow (φ u) hφu_ne with ⟨m, hm_lt, hm_eq⟩
      have hpow1 : (gK ^ m) ^ (p - 1) = 1 := by
        rw [hm_eq, ← map_pow, ZMod.pow_card_sub_one_eq_one hu_ne, map_one]
      rw [← pow_mul] at hpow1
      rcases (hg_pow_eq_one (m * (p - 1))).mp hpow1 with ⟨k, hk⟩
      have hmul : (p - 1) * m = (p - 1) * (N * k) := by
        calc
          (p - 1) * m = m * (p - 1) := mul_comm _ _
          _ = (p - 1) * N * k := hk
          _ = (p - 1) * (N * k) := mul_assoc _ _ _
      have hm_Nk : m = N * k := Nat.eq_of_mul_eq_mul_left (by omega : 0 < p - 1) hmul
      have hk_lt : k < p - 1 := by
        by_contra hge
        have : p - 1 ≤ k := by omega
        have : N * (p - 1) ≤ N * k := Nat.mul_le_mul_left N this
        rw [mul_comm N (p - 1), ← hm_Nk] at this
        omega
      refine Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk_lt, ?_⟩
      rw [← pow_mul, ← hm_Nk, hm_eq]
    have hBA : B = A := by
      symm
      apply Finset.eq_of_subset_of_card_le hAB_sub
      have hcardA : A.card = p - 1 := by
        dsimp [A]
        rw [Finset.card_image_of_injective _ hφ_inj,
          Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)), Finset.card_univ, hZcard]
      have hcardB : B.card ≤ p - 1 :=
        le_trans Finset.card_image_le (by rw [Finset.card_range])
      omega
    intro j
    have hp1_pos : 0 < p - 1 := by omega
    let r := j % (p - 1)
    have hr_lt : r < p - 1 := Nat.mod_lt j hp1_pos
    have hpow_eq : (gK ^ N) ^ j = (gK ^ N) ^ r := by
      have hdiv : (p - 1) * (j / (p - 1)) + r = j := Nat.div_add_mod j (p - 1)
      conv_lhs => rw [← hdiv]
      rw [pow_add, pow_mul]
      have h1 : (gK ^ N) ^ (p - 1) = 1 := by
        rw [← pow_mul, mul_comm N (p - 1)]
        exact (hg_pow_eq_one ((p - 1) * N)).mpr (dvd_refl _)
      rw [h1, one_pow, one_mul]
    have hmemB : (gK ^ N) ^ r ∈ B :=
      Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hr_lt, rfl⟩
    rw [hBA] at hmemB
    rcases Finset.mem_image.mp hmemB with ⟨u, hu_mem, hu_eq⟩
    exact ⟨u, (Finset.mem_erase.mp hu_mem).1, hpow_eq.trans hu_eq.symm⟩
  have hmodN_H₁ : ∀ m : ℕ, gK ^ m ∈ H₁ ↔ gK ^ (m % N) ∈ H₁ := by
    intro m
    have hN_pos : 0 < N := by omega
    have hdiv : N * (m / N) + m % N = m := Nat.div_add_mod m N
    rcases hgN_in_base (m / N) with ⟨u, hu_ne, hu_eq⟩
    have hdecomp : gK ^ m = φ u * gK ^ (m % N) := by
      conv_lhs => rw [← hdiv]
      rw [pow_add, pow_mul, hu_eq]
    rw [hdecomp]
    constructor
    · intro hmem
      have hinv := hH₁_smul u⁻¹ hmem
      have hcancel : φ u⁻¹ * (φ u * gK ^ (m % N)) = gK ^ (m % N) := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hu_ne, map_one, one_mul]
      rwa [hcancel] at hinv
    · exact hH₁_smul u
  -- Non-invariance of `H₁` under multiplication by `gK ^ r` for `1 ≤ r < N`
  have hnot_stab : ∀ {r : ℕ}, 1 ≤ r → r < N → ¬ (∀ z ∈ H₁, gK ^ r * z ∈ H₁) := by
    intro r hr1 hrN hstab
    let z₀ : K := gK ^ r
    have hz₀_not_range : ∀ u : ZMod p, φ u ≠ z₀ := hgK_pow_not_range hr1 hrN
    let S₀ : Finset K :=
      (Finset.univ ×ˢ Finset.univ).image (fun q : ZMod p × ZMod p ↦ φ q.1 + φ q.2 * z₀)
    have hS₀_card : S₀.card = p ^ 2 := by
      dsimp [S₀]
      rw [Finset.card_image_of_injective]
      · rw [Finset.card_univ, Fintype.card_prod, hZcard]
        ring
      · intro q₁ q₂ hq
        dsimp at hq
        have hw : q₁.2 = q₂.2 := by
          by_contra hw_ne
          have hdw : q₁.2 - q₂.2 ≠ 0 := sub_ne_zero.mpr hw_ne
          have hinv : φ (q₁.2 - q₂.2)⁻¹ * φ (q₁.2 - q₂.2) = 1 := by
            rw [← map_mul, inv_mul_cancel₀ hdw, map_one]
          have hrel : φ (q₁.2 - q₂.2) * z₀ = φ (q₂.1 - q₁.1) := by
            simp only [map_sub]
            linear_combination hq
          have hz_eq : φ ((q₁.2 - q₂.2)⁻¹ * (q₂.1 - q₁.1)) = z₀ := by
            have hmul := congrArg (fun x : K ↦ φ (q₁.2 - q₂.2)⁻¹ * x) hrel
            simp only [map_mul] at *
            linear_combination z₀ * hinv - hmul
          exact hz₀_not_range _ hz_eq
        have hu_φ : φ q₁.1 = φ q₂.1 := by
          rw [hw] at hq
          exact add_right_cancel hq
        exact Prod.ext (hφ_inj hu_φ) hw
    have h1_S₀ : (1 : K) ∈ S₀ := by
      refine Finset.mem_image.mpr ⟨(1, 0), Finset.mem_univ _, ?_⟩
      simp
    have hS₀_add : ∀ {x y : K}, x ∈ S₀ → y ∈ S₀ → x + y ∈ S₀ := by
      intro x y hx hy
      rcases Finset.mem_image.mp hx with ⟨q₁, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨q₂, _, rfl⟩
      refine Finset.mem_image.mpr ⟨(q₁.1 + q₂.1, q₁.2 + q₂.2), Finset.mem_univ _, ?_⟩
      simp only [map_add]; ring
    have hS₀_sub : ∀ {x y : K}, x ∈ S₀ → y ∈ S₀ → x - y ∈ S₀ := by
      intro x y hx hy
      rcases Finset.mem_image.mp hx with ⟨q₁, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨q₂, _, rfl⟩
      refine Finset.mem_image.mpr ⟨(q₁.1 - q₂.1, q₁.2 - q₂.2), Finset.mem_univ _, ?_⟩
      simp only [map_sub]; ring
    have hS₀_smul : ∀ (u : ZMod p) {x : K}, x ∈ S₀ → φ u * x ∈ S₀ := by
      intro u x hx
      rcases Finset.mem_image.mp hx with ⟨q, _, rfl⟩
      refine Finset.mem_image.mpr ⟨(u * q.1, u * q.2), Finset.mem_univ _, ?_⟩
      simp only [map_mul]; ring
    have hgS₀_eq_H₁ : S₀.image (fun s ↦ gK * s) = H₁ := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        rcases Finset.mem_image.mp hz with ⟨s, hs, rfl⟩
        rcases Finset.mem_image.mp hs with ⟨q, _, rfl⟩
        have hrew : gK * (φ q.1 + φ q.2 * z₀) = φ q.1 * gK + φ q.2 * (z₀ * gK) := by ring
        rw [hrew]
        exact hH₁_add (hH₁_smul q.1 hgK_mem_H₁) (hH₁_smul q.2 (hstab gK hgK_mem_H₁))
      · rw [Finset.card_image_of_injective _ (mul_right_injective₀ hgK_ne), hS₀_card, hH₁_card]
    have hz₀_sq_mem : z₀ * z₀ ∈ S₀ := by
      have hmem1 : z₀ * gK ∈ H₁ := hstab gK hgK_mem_H₁
      have hmem2 : z₀ * (z₀ * gK) ∈ H₁ := hstab (z₀ * gK) hmem1
      rw [← hgS₀_eq_H₁] at hmem2
      rcases Finset.mem_image.mp hmem2 with ⟨s, hs, hs_eq⟩
      have heq : gK * s = gK * (z₀ * z₀) := by linear_combination hs_eq
      have : s = z₀ * z₀ := mul_left_cancel₀ hgK_ne heq
      rwa [← this]
    have hS₀_mul : ∀ {x y : K}, x ∈ S₀ → y ∈ S₀ → x * y ∈ S₀ := by
      intro x y hx hy
      rcases Finset.mem_image.mp hx with ⟨q₁, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨q₂, _, rfl⟩
      have hexp : (φ q₁.1 + φ q₁.2 * z₀) * (φ q₂.1 + φ q₂.2 * z₀) =
          (φ (q₁.1 * q₂.1) + φ (q₁.1 * q₂.2 + q₁.2 * q₂.1) * z₀) +
            φ (q₁.2 * q₂.2) * (z₀ * z₀) := by
        simp only [map_add, map_mul]; ring
      rw [hexp]
      have hlin : φ (q₁.1 * q₂.1) + φ (q₁.1 * q₂.2 + q₁.2 * q₂.1) * z₀ ∈ S₀ :=
        Finset.mem_image.mpr ⟨(q₁.1 * q₂.1, q₁.1 * q₂.2 + q₁.2 * q₂.1), Finset.mem_univ _, rfl⟩
      exact hS₀_add hlin (hS₀_smul _ hz₀_sq_mem)
    have hS₀_inv : ∀ {s : K}, s ∈ S₀ → s ≠ 0 → s⁻¹ ∈ S₀ := by
      intro s hs hs_ne
      have himg : S₀.image (fun t ↦ s * t) = S₀ := by
        apply Finset.eq_of_subset_of_card_le
        · intro z hz
          rcases Finset.mem_image.mp hz with ⟨t, ht, rfl⟩
          exact hS₀_mul hs ht
        · rw [Finset.card_image_of_injective _ (mul_right_injective₀ hs_ne)]
      have h1_in : (1 : K) ∈ S₀.image (fun t ↦ s * t) := by rwa [himg]
      rcases Finset.mem_image.mp h1_in with ⟨t, ht, hst⟩
      have ht_eq : s⁻¹ = t := by
        apply mul_left_cancel₀ hs_ne
        rw [mul_inv_cancel₀ hs_ne, hst]
      rwa [ht_eq]
    have hex_not_S₀ : ∃ y : K, y ∉ S₀ := by
      by_contra hall
      have huniv : S₀ = Finset.univ := by
        ext y
        simp only [Finset.mem_univ, iff_true]
        by_contra hy
        exact hall ⟨y, hy⟩
      have hcards := congrArg Finset.card huniv
      rw [hS₀_card, Finset.card_univ, hcardK] at hcards
      have : p ^ 2 < p ^ 3 := by nlinarith
      omega
    rcases hex_not_S₀ with ⟨y, hy_not⟩
    have hinj_S₀2 : Set.InjOn (fun q : K × K ↦ q.1 + q.2 * y) (S₀ ×ˢ S₀ : Finset (K × K)) := by
      intro q₁ hq₁ q₂ hq₂ heq
      rcases Finset.mem_product.mp hq₁ with ⟨hq₁1, hq₁2⟩
      rcases Finset.mem_product.mp hq₂ with ⟨hq₂1, hq₂2⟩
      dsimp at heq
      have h2 : q₁.2 = q₂.2 := by
        by_contra hne
        let d : K := q₁.2 - q₂.2
        have hd_mem : d ∈ S₀ := hS₀_sub hq₁2 hq₂2
        have hd_ne : d ≠ 0 := sub_ne_zero.mpr hne
        have hd_inv : d⁻¹ ∈ S₀ := hS₀_inv hd_mem hd_ne
        have hdy : d * y = q₂.1 - q₁.1 := by dsimp [d]; linear_combination heq
        have hy_eq : y = d⁻¹ * (q₂.1 - q₁.1) := by
          rw [← hdy, ← mul_assoc, inv_mul_cancel₀ hd_ne, one_mul]
        rw [hy_eq] at hy_not
        exact hy_not (hS₀_mul hd_inv (hS₀_sub hq₂1 hq₁1))
      have h1 : q₁.1 = q₂.1 := by
        rw [h2] at heq
        exact add_right_cancel heq
      exact Prod.ext h1 h2
    have hcard_p4 : p ^ 4 ≤ p ^ 3 := by
      have hle := Finset.card_le_univ ((S₀ ×ˢ S₀).image (fun q : K × K ↦ q.1 + q.2 * y))
      rw [hcardK, Finset.card_image_of_injOn hinj_S₀2, Finset.card_product, hS₀_card] at hle
      have : p ^ 2 * p ^ 2 = p ^ 4 := by ring
      omega
    have hp3_lt_p4 : p ^ 3 < p ^ 4 := by nlinarith
    omega
  -- Define `V_p = {x ∈ Ico 1 N | gK ^ x ∈ H₁}`
  let V : Finset ℕ := (Finset.Ico 1 N).filter (fun x ↦ gK ^ x ∈ H₁)
  have hV_eq_range : V = (Finset.range N).filter (fun x ↦ gK ^ x ∈ H₁) := by
    ext x
    simp only [V, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hxN⟩, hxH⟩
      exact ⟨hxN, hxH⟩
    · rintro ⟨hxN, hxH⟩
      refine ⟨⟨?_, hxN⟩, hxH⟩
      by_contra hx0
      have : x = 0 := by omega
      rw [this, pow_zero] at hxH
      exact h1_not_H₁ hxH
  -- Bijection `(j, x) ↦ gK ^ (N * j + x)` from `range (p - 1) ×ˢ range N` onto `K \ {0}`
  let Φ : ℕ × ℕ → K := fun q ↦ gK ^ (N * q.1 + q.2)
  have hΦ_inj : Set.InjOn Φ (Finset.range (p - 1) ×ˢ Finset.range N : Finset (ℕ × ℕ)) := by
    intro q₁ hq₁ q₂ hq₂ heq
    rcases Finset.mem_product.mp hq₁ with ⟨hj₁, hx₁⟩
    rcases Finset.mem_product.mp hq₂ with ⟨hj₂, hx₂⟩
    have hj₁' := Finset.mem_range.mp hj₁
    have hx₁' := Finset.mem_range.mp hx₁
    have hj₂' := Finset.mem_range.mp hj₂
    have hx₂' := Finset.mem_range.mp hx₂
    have hlt₁ : N * q₁.1 + q₁.2 < (p - 1) * N := by nlinarith
    have hlt₂ : N * q₂.1 + q₂.2 < (p - 1) * N := by nlinarith
    have hm_eq := hgK_inj hlt₁ hlt₂ heq
    have hx_eq : q₁.2 = q₂.2 := by
      have h1 : (N * q₁.1 + q₁.2) % N = q₁.2 := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hx₁']
      have h2 : (N * q₂.1 + q₂.2) % N = q₂.2 := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hx₂']
      rw [← h1, hm_eq, h2]
    have hj_eq : q₁.1 = q₂.1 := by
      rw [hx_eq] at hm_eq
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < N) (Nat.add_right_cancel hm_eq)
    exact Prod.ext hj_eq hx_eq
  have hΦ_img : (Finset.range (p - 1) ×ˢ Finset.range N).image Φ =
      (Finset.univ : Finset K).erase 0 := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      rcases Finset.mem_image.mp hz with ⟨q, _, rfl⟩
      exact Finset.mem_erase.mpr ⟨pow_ne_zero _ hgK_ne, Finset.mem_univ _⟩
    · rw [Finset.card_image_of_injOn hΦ_inj, Finset.card_product, Finset.card_range,
        Finset.card_range, Finset.card_erase_of_mem (Finset.mem_univ (0 : K)),
        Finset.card_univ, hcardK, hfact]
  -- Cardinality `|V| = p + 1`
  have hV_card : V.card = p + 1 := by
    have hfilt_eq :
        ((Finset.range (p - 1) ×ˢ Finset.range N).filter (fun q ↦ Φ q ∈ H₁)) =
          Finset.range (p - 1) ×ˢ V := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, hV_eq_range]
      constructor
      · rintro ⟨⟨hj, hx⟩, hΦH⟩
        refine ⟨hj, hx, ?_⟩
        dsimp [Φ] at hΦH
        rw [hmodN_H₁, Nat.mul_add_mod, Nat.mod_eq_of_lt hx] at hΦH
        exact hΦH
      · rintro ⟨hj, hx, hxH⟩
        refine ⟨⟨hj, hx⟩, ?_⟩
        dsimp [Φ]
        rw [hmodN_H₁, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
        exact hxH
    have himg_filt :
        ((Finset.range (p - 1) ×ˢ Finset.range N).filter (fun q ↦ Φ q ∈ H₁)).image Φ =
          H₁.erase 0 := by
      ext z
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨q, ⟨_, hqH⟩, rfl⟩
        exact ⟨pow_ne_zero _ hgK_ne, hqH⟩
      · rintro ⟨hz0, hzH⟩
        have hz_mem : z ∈ (Finset.range (p - 1) ×ˢ Finset.range N).image Φ := by
          rw [hΦ_img]
          exact Finset.mem_erase.mpr ⟨hz0, Finset.mem_univ z⟩
        rcases Finset.mem_image.mp hz_mem with ⟨q, hq_mem, rfl⟩
        exact ⟨q, ⟨hq_mem, hzH⟩, rfl⟩
    have hcard_img :
        (((Finset.range (p - 1) ×ˢ Finset.range N).filter (fun q ↦ Φ q ∈ H₁)).image Φ).card =
          (p - 1) * V.card := by
      rw [Finset.card_image_of_injOn (hΦ_inj.mono (Finset.filter_subset _ _)),
        hfilt_eq, Finset.card_product, Finset.card_range]
    rw [himg_filt, Finset.card_erase_of_mem h0_mem_H₁, hH₁_card] at hcard_img
    have hp2_sub : p ^ 2 - 1 = (p - 1) * (p + 1) := by
      zify [show 1 ≤ p by omega, show 1 ≤ p ^ 2 by nlinarith]
      ring
    rw [hp2_sub] at hcard_img
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p - 1) hcard_img.symm
  -- Planar difference count `|{y ∈ V | (y + r) % N ∈ V}| = 1` for every `1 ≤ r < N`
  refine ⟨V, hV_card, hN2, Finset.filter_subset _ _, ?_⟩
  intro r hr
  have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
  have hrN : r < N := (Finset.mem_Ico.mp hr).2
  -- First count `|{z ∈ H₁ | gK ^ r * z ∈ H₁}| = p`
  have hH₁_inter_card : (H₁.filter (fun z ↦ gK ^ r * z ∈ H₁)).card = p := by
    rcases hΨ_surj (gK ^ r * gK) with ⟨⟨c₁, a₁, b₁⟩, h1⟩
    rcases hΨ_surj (gK ^ r * gK ^ 2) with ⟨⟨c₂, a₂, b₂⟩, h2⟩
    have hmul_Ψ : ∀ a b : ZMod p,
        gK ^ r * Ψ (0, a, b) =
          Ψ (a * c₁ + b * c₂, a * a₁ + b * a₂, a * b₁ + b * b₂) := by
      intro a b
      have hdecomp : gK ^ r * Ψ (0, a, b) =
          φ a * (gK ^ r * gK) + φ b * (gK ^ r * gK ^ 2) := by
        dsimp [Ψ]; simp only [map_zero]; ring
      rw [hdecomp, ← h1, ← h2]
      dsimp [Ψ]
      simp only [map_add, map_mul]
      ring
    have hc_not_both_zero : ¬ (c₁ = 0 ∧ c₂ = 0) := by
      rintro ⟨hc₁0, hc₂0⟩
      apply hnot_stab hr1 hrN
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨q, _, rfl⟩
      rw [hmul_Ψ, hc₁0, hc₂0, mul_zero, mul_zero, add_zero]
      exact (hmem_H₁_iff 0 _ _).mpr rfl
    let L : Finset (ZMod p × ZMod p) :=
      (Finset.univ ×ˢ Finset.univ).filter (fun q : ZMod p × ZMod p ↦ q.1 * c₁ + q.2 * c₂ = 0)
    have hbij : H₁.filter (fun z ↦ gK ^ r * z ∈ H₁) =
        L.image (fun q ↦ Ψ (0, q.1, q.2)) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_image, L, Finset.mem_product, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨hzH, hrzH⟩
        rcases Finset.mem_image.mp hzH with ⟨q, _, rfl⟩
        rw [hmul_Ψ, hmem_H₁_iff] at hrzH
        exact ⟨q, hrzH, rfl⟩
      · rintro ⟨q, hq0, rfl⟩
        refine ⟨(hmem_H₁_iff 0 q.1 q.2).mpr rfl, ?_⟩
        rw [hmul_Ψ, hmem_H₁_iff]
        exact hq0
    have hL_inj : Function.Injective (fun q : ZMod p × ZMod p ↦ Ψ (0, q.1, q.2)) := by
      intro q₁ q₂ hq
      have h3 := hΨ_inj hq
      exact Prod.ext (Prod.mk.inj (Prod.mk.inj h3).2).1 (Prod.mk.inj (Prod.mk.inj h3).2).2
    rw [hbij, Finset.card_image_of_injective _ hL_inj]
    by_cases hc₁ : c₁ = 0
    · have hc₂_ne : c₂ ≠ 0 := fun hc₂ ↦ hc_not_both_zero ⟨hc₁, hc₂⟩
      have hL_eq : L = (Finset.univ : Finset (ZMod p)).image (fun a ↦ (a, (0 : ZMod p))) := by
        ext q
        simp only [L, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
          Finset.mem_image, hc₁, mul_zero, zero_add, mul_eq_zero, hc₂_ne, or_false]
        constructor
        · intro hq2
          exact ⟨q.1, Prod.ext rfl hq2.symm⟩
        · rintro ⟨a, rfl⟩
          rfl
      rw [hL_eq, Finset.card_image_of_injective]
      · rw [Finset.card_univ, hZcard]
      · intro a₁' a₂' h
        exact (Prod.mk.inj h).1
    · have hL_eq : L = (Finset.univ : Finset (ZMod p)).image
          (fun b ↦ (-(b * c₂) * c₁⁻¹, b)) := by
        ext q
        simp only [L, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
          Finset.mem_image]
        constructor
        · intro hlin
          refine ⟨q.2, ?_⟩
          have hqa : q.1 * c₁ = -(q.2 * c₂) := eq_neg_of_add_eq_zero_left hlin
          have hqa' : q.1 = -(q.2 * c₂) * c₁⁻¹ := by
            calc
              q.1 = q.1 * (c₁ * c₁⁻¹) := by rw [mul_inv_cancel₀ hc₁, mul_one]
              _ = (q.1 * c₁) * c₁⁻¹ := (mul_assoc _ _ _).symm
              _ = -(q.2 * c₂) * c₁⁻¹ := by rw [hqa]
          exact Prod.ext hqa'.symm rfl
        · rintro ⟨b, rfl⟩
          dsimp
          rw [mul_assoc, inv_mul_cancel₀ hc₁, mul_one, neg_add_cancel]
      rw [hL_eq, Finset.card_image_of_injective]
      · rw [Finset.card_univ, hZcard]
      · intro b₁' b₂' h
        exact (Prod.mk.inj h).2
  -- Relate `|{y ∈ V | (y + r) % N ∈ V}|` to `(H₁.filter (fun z ↦ gK ^ r * z ∈ H₁)).erase 0` via `Φ`
  let W : Finset ℕ := V.filter (fun y ↦ (y + r) % N ∈ V)
  have hfilt2_eq :
      ((Finset.range (p - 1) ×ˢ Finset.range N).filter
        (fun q ↦ Φ q ∈ H₁ ∧ gK ^ r * Φ q ∈ H₁)) =
      Finset.range (p - 1) ×ˢ W := by
    ext q
    simp only [W, Finset.mem_filter, Finset.mem_product, Finset.mem_range, hV_eq_range]
    constructor
    · rintro ⟨⟨hj, hx⟩, h1, h2⟩
      dsimp [Φ] at h1 h2
      rw [hmodN_H₁, Nat.mul_add_mod, Nat.mod_eq_of_lt hx] at h1
      have hmul_pow : gK ^ r * gK ^ (N * q.1 + q.2) = gK ^ (N * q.1 + (q.2 + r)) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hmul_pow, hmodN_H₁, Nat.mul_add_mod] at h2
      exact ⟨hj, ⟨hx, h1⟩, Nat.mod_lt _ (by omega), h2⟩
    · rintro ⟨hj, ⟨hx, h1⟩, _, h2⟩
      refine ⟨⟨hj, hx⟩, ?_, ?_⟩
      · dsimp [Φ]
        rw [hmodN_H₁, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
        exact h1
      · dsimp [Φ]
        have hmul_pow : gK ^ r * gK ^ (N * q.1 + q.2) = gK ^ (N * q.1 + (q.2 + r)) := by
          rw [← pow_add]
          congr 1
          omega
        rw [hmul_pow, hmodN_H₁, Nat.mul_add_mod]
        exact h2
  have himg_filt2 :
      ((Finset.range (p - 1) ×ˢ Finset.range N).filter
        (fun q ↦ Φ q ∈ H₁ ∧ gK ^ r * Φ q ∈ H₁)).image Φ =
      (H₁.filter (fun z ↦ gK ^ r * z ∈ H₁)).erase 0 := by
    ext z
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨q, ⟨_, h1, h2⟩, rfl⟩
      exact ⟨pow_ne_zero _ hgK_ne, h1, h2⟩
    · rintro ⟨hz0, h1, h2⟩
      have hz_mem : z ∈ (Finset.range (p - 1) ×ˢ Finset.range N).image Φ := by
        rw [hΦ_img]
        exact Finset.mem_erase.mpr ⟨hz0, Finset.mem_univ z⟩
      rcases Finset.mem_image.mp hz_mem with ⟨q, hq_mem, rfl⟩
      exact ⟨q, ⟨hq_mem, h1, h2⟩, rfl⟩
  have h0_mem_inter : (0 : K) ∈ H₁.filter (fun z ↦ gK ^ r * z ∈ H₁) := by
    refine Finset.mem_filter.mpr ⟨h0_mem_H₁, ?_⟩
    rw [mul_zero]
    exact h0_mem_H₁
  have hcard_img2 :
      (((Finset.range (p - 1) ×ˢ Finset.range N).filter
        (fun q ↦ Φ q ∈ H₁ ∧ gK ^ r * Φ q ∈ H₁)).image Φ).card =
      (p - 1) * W.card := by
    rw [Finset.card_image_of_injOn (hΦ_inj.mono (Finset.filter_subset _ _)),
      hfilt2_eq, Finset.card_product, Finset.card_range]
  rw [himg_filt2, Finset.card_erase_of_mem h0_mem_inter, hH₁_inter_card] at hcard_img2
  have hmul1 : (p - 1) * W.card = (p - 1) * 1 := by omega
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p - 1) hmul1

/-- **Negative Resolution of Perarnau–Serra Open Problem 10 for Dense Quasirandom Sidon (`B₂`)
Sets**: for every prime `p`, there exists a Sidon (`B₂`) speed set `V ⊆ {1, …, p² + p}` of size
`|V| = p + 1` with exact `ℤ / (p² + p + 1)ℤ`-Fourier bias `√p` (`= o(|V|)`) and maximum loneliness
at most `6 * √(√p / (p + 1)) < 6 / √(√p) → 0`. -/
theorem exists_quasirandom_sidon_maxLoneliness_le (p : ℕ) (hp : p.Prime) :
    ∃ V : Finset ℕ,
      V ⊆ Finset.Ico 1 (p ^ 2 + p + 1) ∧
      V.card = p + 1 ∧
      IsSidonFinset V ∧
      fourierBiasMod V (p ^ 2 + p + 1) = Real.sqrt (p : ℝ) ∧
      (∀ t : ℝ, ∃ v ∈ V,
        distInt (t * (v : ℝ)) ≤ 6 * Real.sqrt (Real.sqrt (p : ℝ) / ((p : ℝ) + 1))) ∧
      (∀ t : ℝ, ∃ v ∈ V,
        distInt (t * (v : ℝ)) < 6 / Real.sqrt (Real.sqrt (p : ℝ))) := by
  rcases exists_singer_planarDifferenceSetMod p hp with ⟨V, hcard, hplanar⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hsqrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hbias : fourierBiasMod V (p ^ 2 + p + 1) = Real.sqrt (p : ℝ) := by
    rw [hplanar.fourierBiasMod_eq, hcard]
    push_cast
    rw [add_sub_cancel_right]
  have hml : ∀ t : ℝ, ∃ v ∈ V,
      distInt (t * (v : ℝ)) ≤ 6 * Real.sqrt (Real.sqrt (p : ℝ) / ((p : ℝ) + 1)) := by
    intro t
    rcases hplanar.maxLoneliness_le t with ⟨v, hv, hdist⟩
    rw [hcard] at hdist
    push_cast at hdist
    rw [add_sub_cancel_right] at hdist
    exact ⟨v, hv, hdist⟩
  have hstrict :
      6 * Real.sqrt (Real.sqrt (p : ℝ) / ((p : ℝ) + 1)) <
        6 / Real.sqrt (Real.sqrt (p : ℝ)) := by
    have hdiv_lt : Real.sqrt (p : ℝ) / ((p : ℝ) + 1) < 1 / Real.sqrt (p : ℝ) := by
      have h1 : Real.sqrt (p : ℝ) / ((p : ℝ) + 1) < Real.sqrt (p : ℝ) / (p : ℝ) :=
        div_lt_div_of_pos_left hsqrt_pos hp_pos (by linarith)
      have h2 : Real.sqrt (p : ℝ) / (p : ℝ) = 1 / Real.sqrt (p : ℝ) := by
        rw [div_eq_div_iff (ne_of_gt hp_pos) (ne_of_gt hsqrt_pos), one_mul,
          Real.mul_self_sqrt (le_of_lt hp_pos)]
      rwa [h2] at h1
    have hrt_lt : Real.sqrt (Real.sqrt (p : ℝ) / ((p : ℝ) + 1)) <
        1 / Real.sqrt (Real.sqrt (p : ℝ)) := by
      have hlt := (Real.sqrt_lt_sqrt_iff (by positivity)).mpr hdiv_lt
      rwa [Real.sqrt_div zero_le_one, Real.sqrt_one] at hlt
    calc
      6 * Real.sqrt (Real.sqrt (p : ℝ) / ((p : ℝ) + 1))
        < 6 * (1 / Real.sqrt (Real.sqrt (p : ℝ))) :=
          mul_lt_mul_of_pos_left hrt_lt (by norm_num)
      _ = 6 / Real.sqrt (Real.sqrt (p : ℝ)) := mul_one_div 6 _
  refine ⟨V, hplanar.2.1, hcard, hplanar.isSidonFinset, hbias, hml, ?_⟩
  intro t
  rcases hml t with ⟨v, hv, hdist⟩
  exact ⟨v, hv, lt_of_le_of_lt hdist hstrict⟩

/-- Ordered positive integer tuple formulation (`IsPositiveStrictMono`, `MaxLonelinessAtMost`) of
`exists_quasirandom_sidon_maxLoneliness_le`. -/
theorem exists_quasirandom_sidon_tuple_maxLonelinessAtMost (p : ℕ) (hp : p.Prime) :
    ∃ v : Fin (p + 1) → ℤ,
      IsPositiveStrictMono v ∧
      (∀ i : Fin (p + 1), v i ≤ (p ^ 2 + p : ℤ)) ∧
      IsSidonFinset (speedFinset v) ∧
      fourierBiasMod (speedFinset v) (p ^ 2 + p + 1) = Real.sqrt (p : ℝ) ∧
      MaxLonelinessAtMost v (6 * Real.sqrt (Real.sqrt (p : ℝ) / ((p : ℝ) + 1))) := by
  rcases exists_quasirandom_sidon_maxLoneliness_le p hp with
    ⟨V, hV_sub, hV_card, hSidon, hbias, _, _⟩
  let e : Fin (p + 1) ↪o ℕ := V.orderEmbOfFin hV_card
  let v : Fin (p + 1) → ℤ := fun i ↦ (e i : ℤ)
  have hv_pos_mono : IsPositiveStrictMono v := by
    refine ⟨?_, ?_⟩
    · intro i
      have hmem : e i ∈ V := Finset.orderEmbOfFin_mem V hV_card i
      have h1 : 1 ≤ e i := (Finset.mem_Ico.mp (hV_sub hmem)).1
      dsimp [v]
      omega
    · intro i j hij
      dsimp [v]
      exact Int.ofNat_lt.mpr (e.strictMono hij)
  have hv_bound_lt : ∀ i : Fin (p + 1), v i < ((p ^ 2 + p + 1 : ℕ) : ℤ) := by
    intro i
    have hmem : e i ∈ V := Finset.orderEmbOfFin_mem V hV_card i
    have hlt : e i < p ^ 2 + p + 1 := (Finset.mem_Ico.mp (hV_sub hmem)).2
    dsimp [v]
    exact Int.ofNat_lt.mpr hlt
  have hv_bound_le : ∀ i : Fin (p + 1), v i ≤ (p ^ 2 + p : ℤ) := by
    intro i
    have := hv_bound_lt i
    push_cast at this
    omega
  have hspeed_eq : speedFinset v = V := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      dsimp [v]
      exact Finset.orderEmbOfFin_mem V hV_card i
    · rw [card_speedFinset hv_pos_mono, hV_card]
  have hN2 : 2 ≤ p ^ 2 + p + 1 := by
    have := hp.two_le
    nlinarith
  have hml := maxLonelinessAtMost_six_sqrt_fourierBiasMod
    (by omega : 1 ≤ p + 1) hN2 hv_pos_mono hv_bound_lt
  rw [hspeed_eq, hbias] at hml
  push_cast at hml
  exact ⟨v, hv_pos_mono, hv_bound_le, hspeed_eq.symm ▸ hSidon, hspeed_eq.symm ▸ hbias, hml⟩

end TruthMines.LonelyRunnerQuasirandomSidon
