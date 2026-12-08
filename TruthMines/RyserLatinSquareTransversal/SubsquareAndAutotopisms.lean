module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring
public import TruthMines.RyserLatinSquareTransversal.Defs

/-!
# Subsquare Extension and Prime-Order Autotopism Transversal Theorems

This file formalizes the unsigned transversal theorems for Latin squares with maximal subsquares or
prime-order autotopisms:

1. **Outside-Cell Regularity for Latin Subsquares** (`card_outside_cols_eq`,
   `card_outside_rows_eq`, `card_outside_rows_of_outside_symbol_eq`, `two_mul_card_le_of_subsquare`):
   For any Latin square `L` of order `n` and proper Latin subsquare `(R, C, S)` of order `f < n`,
   `2 * f ≤ n`, and every outside row `i ∉ R`, outside column `j ∉ C`, and outside symbol `s ∉ S`
   belongs to exactly `n - 2 * f` all-outside cells `(i, j) ∈ Rᶜ × Cᶜ` with `L i j ∈ Sᶜ`.
2. **Heinrich's `2f + 1` Subsquare Transversal Extension** (`transversal_of_maximal_subsquare`):
   Every Latin square `L` of order `n = 2 * f + 1` containing a Latin subsquare `(R, C, S)` of
   order `f` that possesses a transversal itself possesses a full transversal.
3. **Odd-Prime Self-Autotopism Transversal Theorem** (`transversal_of_odd_prime_self_autotopism`):
   Every Latin square `L` of odd prime order `p` admitting a nontrivial autotopism `(α, β, γ)` with
   `α ^ p = 1`, `β ^ p = 1`, `γ ^ p = 1` possesses a full transversal.
4. **Prime-Order Autotopism Fixed-Subsquare Structure & 1-Moving-Cycle Extension**
   (`autotopism_fixed_subsquare_of_not_dvd`, `transversal_of_prime_autotopism_one_moving_cycle`):
   Whenever `p` is prime, `p ∤ n`, and `(α, β, γ)` is a nontrivial order-`p` autotopism of `L`,
   the fixed sets `(fixSet α, fixSet β, fixSet γ)` automatically form a nonempty proper Latin
   subsquare of some order `f' < n` with `2 * f' ≤ n` and `p ∣ (n - f')`. In particular, when
   `n = p + f` with `1 ≤ f < p`, `f' = f` is forced and a transversal of the fixed subsquare
   guarantees a transversal of `L` by adjoining one cell orbit.
5. **`2 × 2 × 2` Odd-Regular Complementary-Triple Lemma & 2-Moving-Cycles Extension**
   (`two_by_two_by_two_odd_regular_complementary_pair`,
   `transversal_of_prime_autotopism_two_moving_cycles`):
   Every `2 × 2 × 2` nonnegative integer tensor whose six `2 × 2` axis-plane sums equal the same
   odd integer `d` admits a positive complementary pair `0 < w a b c ∧ 0 < w (!a) (!b) (!c)`.
   Consequently, for every prime `p` and odd integer `f < p`, every Latin square `L` of order
   `n = 2 * p + f` admitting a nontrivial order-`p` autotopism `(α, β, γ)` has fixed subsquare of
   order `f` (with two moving `p`-cycles on each coordinate), and a transversal of the fixed
   subsquare guarantees a transversal of `L` by adjoining two complementary cell orbits.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.RyserLatinSquareTransversal

/-! ## Section 1: Outside-cell regularity of Latin subsquares and Heinrich's `2f + 1` theorem -/

/-- Within any row `i ∈ R` of a Latin subsquare `(R, C, S)`, an entry `L i j` belongs to `S` if
and only if `j ∈ C`. -/
theorem subsquare_mem_S_iff_mem_C {n : ℕ} {L : Fin n → Fin n → Fin n}
    (hL : IsLatinSquare L) {R C S : Finset (Fin n)} (hSub : IsLatinSubsquare L R C S)
    {i : Fin n} (hi : i ∈ R) (j : Fin n) :
    L i j ∈ S ↔ j ∈ C := by
  rcases hSub with ⟨hRC, hCS, hMap⟩
  constructor
  · intro hjs
    have hcard_img : (C.image (L i)).card = C.card :=
      Finset.card_image_of_injective C (hL.1 i).1
    have hsub_img : C.image (L i) ⊆ S := by
      intro s hs
      obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hs
      exact hMap i hi j' hj'
    have heq_img : C.image (L i) = S :=
      Finset.eq_of_subset_of_card_le hsub_img (by rw [hcard_img, hCS])
    rw [← heq_img, Finset.mem_image] at hjs
    obtain ⟨j', hj', heq⟩ := hjs
    exact (hL.1 i).1 heq ▸ hj'
  · intro hjc
    exact hMap i hi j hjc

/-- Within any column `j ∈ C` of a Latin subsquare `(R, C, S)`, an entry `L i j` belongs to `S` if
and only if `i ∈ R`. -/
theorem subsquare_mem_S_iff_mem_R {n : ℕ} {L : Fin n → Fin n → Fin n}
    (hL : IsLatinSquare L) {R C S : Finset (Fin n)} (hSub : IsLatinSubsquare L R C S)
    (i : Fin n) {j : Fin n} (hj : j ∈ C) :
    L i j ∈ S ↔ i ∈ R := by
  rcases hSub with ⟨hRC, hCS, hMap⟩
  constructor
  · intro his
    have hcard_img : (R.image (fun i' => L i' j)).card = R.card :=
      Finset.card_image_of_injective R (hL.2 j).1
    have hsub_img : R.image (fun i' => L i' j) ⊆ S := by
      intro s hs
      obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hs
      exact hMap i' hi' j hj
    have heq_img : R.image (fun i' => L i' j) = S :=
      Finset.eq_of_subset_of_card_le hsub_img (by rw [hcard_img, hRC, hCS])
    rw [← heq_img, Finset.mem_image] at his
    obtain ⟨i', hi', heq⟩ := his
    exact (hL.2 j).1 heq ▸ hi'
  · intro hir
    exact hMap i hir j hj

/-- For every outside row `i ∉ R` of a Latin subsquare `(R, C, S)`, `2 * R.card ≤ n` and the number
of columns `j ∉ C` whose symbol `L i j` also lies outside `S` is `n - 2 * R.card`. -/
theorem card_outside_cols_eq_and_le {n : ℕ} {L : Fin n → Fin n → Fin n}
    (hL : IsLatinSquare L) {R C S : Finset (Fin n)} (hSub : IsLatinSubsquare L R C S)
    {i : Fin n} (hi : i ∉ R) :
    2 * R.card ≤ n ∧
      (Finset.univ.filter fun j : Fin n => j ∉ C ∧ L i j ∉ S).card = n - 2 * R.card := by
  classical
  rcases hSub with ⟨hRC, hCS, hMap⟩
  let eRow : Fin n ≃ Fin n := Equiv.ofBijective (L i) (hL.1 i)
  let JS : Finset (Fin n) := S.image eRow.symm
  have hmem_JS : ∀ j : Fin n, j ∈ JS ↔ L i j ∈ S := by
    intro j
    simp only [JS, Finset.mem_image]
    constructor
    · rintro ⟨s, hs, rfl⟩
      have : L i (eRow.symm s) = eRow (eRow.symm s) := rfl
      rwa [this, Equiv.apply_symm_apply]
    · intro hjs
      exact ⟨L i j, hjs, Equiv.symm_apply_apply eRow j⟩
  have hcard_JS : JS.card = R.card := by
    rw [Finset.card_image_of_injective S eRow.symm.injective, ← hCS, ← hRC]
  have hdisj : Disjoint C JS := by
    rw [Finset.disjoint_left]
    intro j hjC hjJS
    have hjs : L i j ∈ S := (hmem_JS j).mp hjJS
    exact hi ((subsquare_mem_S_iff_mem_R hL ⟨hRC, hCS, hMap⟩ i hjC).mp hjs)
  have hcard_union : (C ∪ JS).card = 2 * R.card := by
    rw [Finset.card_union_of_disjoint hdisj, ← hRC, hcard_JS, two_mul]
  have hle : 2 * R.card ≤ n := by
    have hsub : (C ∪ JS).card ≤ (Finset.univ : Finset (Fin n)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rwa [hcard_union, Finset.card_univ, Fintype.card_fin] at hsub
  have hfilter_eq :
      (Finset.univ.filter fun j : Fin n => j ∉ C ∧ L i j ∉ S) =
        (Finset.univ : Finset (Fin n)) \ (C ∪ JS) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union,
      true_and, not_or, hmem_JS]
  rw [hfilter_eq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
    hcard_union]
  exact ⟨hle, rfl⟩

theorem two_mul_card_le_of_subsquare {n : ℕ} {L : Fin n → Fin n → Fin n}
    (hL : IsLatinSquare L) {R C S : Finset (Fin n)} (hSub : IsLatinSubsquare L R C S)
    (hProper : R.card < n) :
    2 * R.card ≤ n := by
  classical
  have hpos : 0 < ((Finset.univ : Finset (Fin n)) \ R).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
  exact (card_outside_cols_eq_and_le hL hSub (Finset.mem_sdiff.mp hi).2).1

theorem card_outside_cols_eq {n : ℕ} {L : Fin n → Fin n → Fin n}
    (hL : IsLatinSquare L) {R C S : Finset (Fin n)} (hSub : IsLatinSubsquare L R C S)
    {i : Fin n} (hi : i ∉ R) :
    (Finset.univ.filter fun j : Fin n => j ∉ C ∧ L i j ∉ S).card = n - 2 * R.card :=
  (card_outside_cols_eq_and_le hL hSub hi).2

/-- For every outside column `j ∉ C` of a Latin subsquare `(R, C, S)`, the number of rows `i ∉ R`
whose symbol `L i j` also lies outside `S` is `n - 2 * R.card`. -/
theorem card_outside_rows_eq {n : ℕ} {L : Fin n → Fin n → Fin n}
    (hL : IsLatinSquare L) {R C S : Finset (Fin n)} (hSub : IsLatinSubsquare L R C S)
    {j : Fin n} (hj : j ∉ C) :
    (Finset.univ.filter fun i : Fin n => i ∉ R ∧ L i j ∉ S).card = n - 2 * R.card := by
  classical
  rcases hSub with ⟨hRC, hCS, hMap⟩
  let eCol : Fin n ≃ Fin n := Equiv.ofBijective (fun i => L i j) (hL.2 j)
  let IS : Finset (Fin n) := S.image eCol.symm
  have hmem_IS : ∀ i : Fin n, i ∈ IS ↔ L i j ∈ S := by
    intro i
    simp only [IS, Finset.mem_image]
    constructor
    · rintro ⟨s, hs, rfl⟩
      have : L (eCol.symm s) j = eCol (eCol.symm s) := rfl
      rwa [this, Equiv.apply_symm_apply]
    · intro his
      exact ⟨L i j, his, Equiv.symm_apply_apply eCol i⟩
  have hcard_IS : IS.card = R.card := by
    rw [Finset.card_image_of_injective S eCol.symm.injective, ← hCS, ← hRC]
  have hdisj : Disjoint R IS := by
    rw [Finset.disjoint_left]
    intro i hiR hiIS
    have his : L i j ∈ S := (hmem_IS i).mp hiIS
    exact hj ((subsquare_mem_S_iff_mem_C hL ⟨hRC, hCS, hMap⟩ hiR j).mp his)
  have hcard_union : (R ∪ IS).card = 2 * R.card := by
    rw [Finset.card_union_of_disjoint hdisj, hcard_IS, two_mul]
  have hfilter_eq :
      (Finset.univ.filter fun i : Fin n => i ∉ R ∧ L i j ∉ S) =
        (Finset.univ : Finset (Fin n)) \ (R ∪ IS) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union,
      true_and, not_or, hmem_IS]
  rw [hfilter_eq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
    hcard_union]

/-- For every outside symbol `s ∉ S` of a Latin subsquare `(R, C, S)`, the number of outside rows
`i ∉ R` whose unique `s`-entry lies in an outside column `j ∉ C` is `n - 2 * R.card`. -/
theorem card_outside_rows_of_outside_symbol_eq {n : ℕ} {L : Fin n → Fin n → Fin n}
    (hL : IsLatinSquare L) {R C S : Finset (Fin n)} (hSub : IsLatinSubsquare L R C S)
    {s : Fin n} (hs : s ∉ S) :
    (Finset.univ.filter fun i : Fin n => i ∉ R ∧ ∃ j : Fin n, j ∉ C ∧ L i j = s).card =
      n - 2 * R.card := by
  classical
  rcases hSub with ⟨hRC, hCS, hMap⟩
  let colOf : Fin n → Fin n := fun i => (Equiv.ofBijective (L i) (hL.1 i)).symm s
  have hL_colOf : ∀ i : Fin n, L i (colOf i) = s := fun i =>
    Equiv.apply_symm_apply (Equiv.ofBijective (L i) (hL.1 i)) s
  have hcolOf_inj : Function.Injective colOf := by
    intro i₁ i₂ heq
    have : L i₁ (colOf i₁) = L i₂ (colOf i₁) := by
      rw [hL_colOf i₁, heq, hL_colOf i₂]
    exact (hL.2 (colOf i₁)).1 this
  have hcolOf_bij : Function.Bijective colOf := Finite.injective_iff_bijective.mp hcolOf_inj
  let eColOf : Fin n ≃ Fin n := Equiv.ofBijective colOf hcolOf_bij
  let IC : Finset (Fin n) := C.image eColOf.symm
  have hmem_IC : ∀ i : Fin n, i ∈ IC ↔ colOf i ∈ C := by
    intro i
    simp only [IC, Finset.mem_image]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have : colOf (eColOf.symm j) = eColOf (eColOf.symm j) := rfl
      rwa [this, Equiv.apply_symm_apply]
    · intro hic
      exact ⟨colOf i, hic, Equiv.symm_apply_apply eColOf i⟩
  have hcard_IC : IC.card = R.card := by
    rw [Finset.card_image_of_injective C eColOf.symm.injective, ← hRC]
  have hdisj : Disjoint R IC := by
    rw [Finset.disjoint_left]
    intro i hiR hiIC
    have hic : colOf i ∈ C := (hmem_IC i).mp hiIC
    exact hs (hL_colOf i ▸ hMap i hiR (colOf i) hic)
  have hcard_union : (R ∪ IC).card = 2 * R.card := by
    rw [Finset.card_union_of_disjoint hdisj, hcard_IC, two_mul]
  have hfilter_eq :
      (Finset.univ.filter fun i : Fin n => i ∉ R ∧ ∃ j : Fin n, j ∉ C ∧ L i j = s) =
        (Finset.univ : Finset (Fin n)) \ (R ∪ IC) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union,
      true_and, not_or, hmem_IC]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨j, hjC, hLij⟩
      have hjeq : j = colOf i := (hL.1 i).1 (hLij.trans (hL_colOf i).symm)
      rwa [← hjeq]
    · intro hnotC
      exact ⟨colOf i, hnotC, hL_colOf i⟩
  rw [hfilter_eq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
    hcard_union]

/-- **Heinrich's `2f + 1` Subsquare Transversal Extension Theorem:** Every Latin square `L` of
order `n = 2 * f + 1` containing a Latin subsquare `(R, C, S)` of order `f` (`R.card = f`) that
has a transversal possesses a full transversal. -/
theorem transversal_of_maximal_subsquare {n : ℕ} {L : Fin n → Fin n → Fin n}
    (hL : IsLatinSquare L) {R C S : Finset (Fin n)} (hSub : IsLatinSubsquare L R C S)
    (hn : n = 2 * R.card + 1) (hSubT : SubsquareHasTransversal L R C S) :
    HasTransversal L := by
  classical
  obtain ⟨c_in, hBijC, hBijS⟩ := hSubT
  have hdiff1 : n - 2 * R.card = 1 := by omega
  have hex_out : ∀ i : Fin n, i ∉ R → ∃ j : Fin n, j ∉ C ∧ L i j ∉ S := by
    intro i hi
    have hpos : 0 < (Finset.univ.filter fun j : Fin n => j ∉ C ∧ L i j ∉ S).card := by
      rw [card_outside_cols_eq hL hSub hi, hdiff1]
      omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
    exact ⟨j, (Finset.mem_filter.mp hj).2⟩
  let c : Fin n → Fin n := fun i =>
    if hi : i ∈ R then c_in i else Classical.choose (hex_out i hi)
  have hc_out : ∀ {i : Fin n} (hi : i ∉ R), c i ∉ C ∧ L i (c i) ∉ S := by
    intro i hi
    simp only [c, hi, ↓reduceDIte]
    exact Classical.choose_spec (hex_out i hi)
  have hc_in : ∀ {i : Fin n} (hi : i ∈ R), c i ∈ C ∧ L i (c i) ∈ S := by
    intro i hi
    simp only [c, hi, ↓reduceDIte]
    exact ⟨hBijC.mapsTo hi, hBijS.mapsTo hi⟩
  refine ⟨c, Finite.injective_iff_bijective.mp ?_, Finite.injective_iff_bijective.mp ?_⟩
  · intro i₁ i₂ heq
    by_cases h1 : i₁ ∈ R <;> by_cases h2 : i₂ ∈ R
    · simp only [c, h1, h2, ↓reduceDIte] at heq
      exact hBijC.injOn h1 h2 heq
    · exfalso
      exact (hc_out h2).1 (heq ▸ (hc_in h1).1)
    · exfalso
      exact (hc_out h1).1 (heq.symm ▸ (hc_in h2).1)
    · have hj_notC : c i₁ ∉ C := (hc_out h1).1
      have hcard1 : (Finset.univ.filter fun i : Fin n => i ∉ R ∧ L i (c i₁) ∉ S).card = 1 := by
        rw [card_outside_rows_eq hL hSub hj_notC, hdiff1]
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard1
      have hm1 : i₁ ∈ ({u} : Finset (Fin n)) := by
        rw [← hu, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, h1, (hc_out h1).2⟩
      have hm2 : i₂ ∈ ({u} : Finset (Fin n)) := by
        rw [← hu, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, h2, heq ▸ (hc_out h2).2⟩
      rw [Finset.mem_singleton] at hm1 hm2
      exact hm1.trans hm2.symm
  · intro i₁ i₂ heq
    dsimp at heq
    by_cases h1 : i₁ ∈ R <;> by_cases h2 : i₂ ∈ R
    · have h12 : L i₁ (c_in i₁) = L i₂ (c_in i₂) := by
        simpa [c, h1, h2] using heq
      exact hBijS.injOn h1 h2 h12
    · exfalso
      exact (hc_out h2).2 (heq ▸ (hc_in h1).2)
    · exfalso
      exact (hc_out h1).2 (heq.symm ▸ (hc_in h2).2)
    · have hs_notS : L i₁ (c i₁) ∉ S := (hc_out h1).2
      have hcard1 : (Finset.univ.filter fun i : Fin n =>
          i ∉ R ∧ ∃ j : Fin n, j ∉ C ∧ L i j = L i₁ (c i₁)).card = 1 := by
        rw [card_outside_rows_of_outside_symbol_eq hL hSub hs_notS, hdiff1]
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard1
      have hm1 : i₁ ∈ ({u} : Finset (Fin n)) := by
        rw [← hu, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, h1, ⟨c i₁, (hc_out h1).1, rfl⟩⟩
      have hm2 : i₂ ∈ ({u} : Finset (Fin n)) := by
        rw [← hu, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, h2, ⟨c i₂, (hc_out h2).1, heq.symm⟩⟩
      rw [Finset.mem_singleton] at hm1 hm2
      exact hm1.trans hm2.symm

/-! ## Section 2: Prime-order permutations, `p`-orbits, and fixed-point sets -/

/-- The fixed-point set `{x : Fin n | τ x = x}` of a permutation `τ`. -/
def fixSet {n : ℕ} (τ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun x => τ x = x

theorem mem_fixSet {n : ℕ} (τ : Equiv.Perm (Fin n)) (x : Fin n) :
    x ∈ fixSet τ ↔ τ x = x := by
  simp [fixSet]

theorem fixSet_eq_univ_iff {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    fixSet τ = Finset.univ ↔ τ = 1 := by
  constructor
  · intro h
    refine Equiv.Perm.ext fun x => ?_
    have hx : x ∈ fixSet τ := h ▸ Finset.mem_univ x
    simpa [fixSet] using hx
  · rintro rfl
    ext x
    simp [fixSet]

theorem pow_mod_eq_pow {n p : ℕ} {τ : Equiv.Perm (Fin n)} (hτ : τ ^ p = 1) (m : ℕ) :
    τ ^ (m % p) = τ ^ m := by
  conv_rhs => rw [← Nat.div_add_mod m p]
  rw [pow_add, pow_mul, hτ, one_pow, one_mul]

theorem autotopism_pow {n : ℕ} {L : Fin n → Fin n → Fin n}
    {α β γ : Equiv.Perm (Fin n)} (hAuto : IsAutotopism L α β γ) (t : ℕ) (i j : Fin n) :
    L ((α ^ t) i) ((β ^ t) j) = (γ ^ t) (L i j) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      Equiv.Perm.mul_apply, hAuto, ih]

/-- If `τ ^ p = 1` with `p` prime and `τ x ≠ x`, then `(τ ^ m) x = x ↔ p ∣ m`. -/
theorem pow_apply_eq_self_iff_dvd {n p : ℕ} {τ : Equiv.Perm (Fin n)}
    (hp : Nat.Prime p) (hτ : τ ^ p = 1) {x : Fin n} (hx : τ x ≠ x) (m : ℕ) :
    (τ ^ m) x = x ↔ p ∣ m := by
  classical
  constructor
  · intro hmx
    have hex : ∃ t : ℕ, 0 < t ∧ (τ ^ t) x = x :=
      ⟨p, hp.pos, by simp [hτ]⟩
    let t₀ : ℕ := Nat.find hex
    have ht₀_spec : 0 < t₀ ∧ (τ ^ t₀) x = x := Nat.find_spec hex
    have ht₀_min : ∀ r < t₀, (τ ^ r) x = x → r = 0 := by
      intro r hr hrx
      by_contra hr0
      exact Nat.find_min hex hr ⟨Nat.pos_iff_ne_zero.mpr hr0, hrx⟩
    have hdvd_of_fix : ∀ u : ℕ, (τ ^ u) x = x → t₀ ∣ u := by
      intro u hu
      have hmul_fix : ∀ q : ℕ, (τ ^ (t₀ * q)) x = x := by
        intro q
        induction q with
        | zero => simp
        | succ q ih =>
          rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, ht₀_spec.2, ih]
      have hmod_fix : (τ ^ (u % t₀)) x = x := by
        have hdiv : u % t₀ + t₀ * (u / t₀) = u := by
          rw [add_comm]
          exact Nat.div_add_mod u t₀
        rw [← hdiv, pow_add, Equiv.Perm.mul_apply, hmul_fix] at hu
        exact hu
      have hrem0 : u % t₀ = 0 := ht₀_min (u % t₀) (Nat.mod_lt u ht₀_spec.1) hmod_fix
      exact Nat.dvd_of_mod_eq_zero hrem0
    have ht₀_dvd_p : t₀ ∣ p := hdvd_of_fix p (by simp [hτ])
    rcases hp.eq_one_or_self_of_dvd t₀ ht₀_dvd_p with ht1 | htp
    · exfalso
      have : τ x = x := by simpa [ht1] using ht₀_spec.2
      exact hx this
    · rw [← htp]
      exact hdvd_of_fix m hmx
  · rintro ⟨q, rfl⟩
    rw [pow_mul, hτ, one_pow, Equiv.Perm.one_apply]

/-- The `ZMod p`-parametrized `τ`-orbit of `x : Fin n`. -/
def pOrbit {n : ℕ} (p : ℕ) [NeZero p] (τ : Equiv.Perm (Fin n)) (x : Fin n) : Finset (Fin n) :=
  Finset.univ.image fun t : ZMod p => (τ ^ t.val) x

theorem pOrbit_map_inj {n p : ℕ} [NeZero p] {τ : Equiv.Perm (Fin n)}
    (hp : Nat.Prime p) (hτ : τ ^ p = 1) {x : Fin n} (hx : x ∉ fixSet τ) :
    Function.Injective (fun t : ZMod p => (τ ^ t.val) x) := by
  intro t₁ t₂ heq
  have hx' : τ x ≠ x := by simpa [fixSet] using hx
  have hcancel : (τ ^ (t₁ - t₂).val) x = x := by
    have hL1 : (τ ^ ((-t₂).val)) ((τ ^ t₁.val) x) = (τ ^ (t₁ - t₂).val) x := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, ← pow_mod_eq_pow hτ, ← ZMod.val_add]
      have hsub_eq : -t₂ + t₁ = t₁ - t₂ := by ring
      rw [hsub_eq]
    have hR1 : (τ ^ ((-t₂).val)) ((τ ^ t₂.val) x) = x := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, ← pow_mod_eq_pow hτ, ← ZMod.val_add,
        neg_add_cancel, ZMod.val_zero, pow_zero, Equiv.Perm.one_apply]
    dsimp at heq
    rw [← hL1, heq, hR1]
  have hdvd : p ∣ (t₁ - t₂).val := (pow_apply_eq_self_iff_dvd hp hτ hx' _).mp hcancel
  have hval0 : (t₁ - t₂).val = 0 :=
    Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt (t₁ - t₂))
  have hsub0 : t₁ - t₂ = 0 :=
    ZMod.val_injective p (hval0.trans (ZMod.val_zero (n := p)).symm)
  exact sub_eq_zero.mp hsub0

theorem card_pOrbit {n p : ℕ} [NeZero p] {τ : Equiv.Perm (Fin n)}
    (hp : Nat.Prime p) (hτ : τ ^ p = 1) {x : Fin n} (hx : x ∉ fixSet τ) :
    (pOrbit p τ x).card = p := by
  unfold pOrbit
  rw [Finset.card_image_of_injective _ (pOrbit_map_inj hp hτ hx), Finset.card_univ, ZMod.card]

theorem mem_pOrbit_self {n p : ℕ} [NeZero p] (τ : Equiv.Perm (Fin n)) (x : Fin n) :
    x ∈ pOrbit p τ x := by
  unfold pOrbit
  rw [Finset.mem_image]
  exact ⟨0, Finset.mem_univ _, by simp⟩

theorem pOrbit_subset_sdiff_fixSet {n p : ℕ} [NeZero p] {τ : Equiv.Perm (Fin n)}
    (_hτ : τ ^ p = 1) {x : Fin n} (hx : x ∉ fixSet τ) :
    pOrbit p τ x ⊆ (Finset.univ : Finset (Fin n)) \ fixSet τ := by
  intro y hy
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hy
  rw [Finset.mem_sdiff, mem_fixSet]
  refine ⟨Finset.mem_univ _, fun hfix => hx ?_⟩
  rw [mem_fixSet]
  have hcomm : (τ ^ t.val) (τ x) = (τ ^ t.val) x := by
    calc (τ ^ t.val) (τ x) = (τ ^ t.val * τ) x := rfl
      _ = (τ * τ ^ t.val) x := by rw [← pow_succ, ← pow_succ']
      _ = τ ((τ ^ t.val) x) := rfl
      _ = (τ ^ t.val) x := hfix
  exact (τ ^ t.val).injective hcomm

theorem pOrbit_eq_of_mem {n p : ℕ} [NeZero p] {τ : Equiv.Perm (Fin n)}
    (hτ : τ ^ p = 1) {x y : Fin n} (hy : y ∈ pOrbit p τ x) :
    pOrbit p τ y = pOrbit p τ x := by
  obtain ⟨t₀, _, rfl⟩ := Finset.mem_image.mp hy
  ext z
  simp only [pOrbit, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨u + t₀, ?_⟩
    rw [ZMod.val_add, pow_mod_eq_pow hτ, pow_add, Equiv.Perm.mul_apply]
  · rintro ⟨v, rfl⟩
    refine ⟨v - t₀, ?_⟩
    have hstep : (τ ^ (v - t₀ + t₀).val) x = (τ ^ (v - t₀).val) ((τ ^ t₀.val) x) := by
      rw [ZMod.val_add, pow_mod_eq_pow hτ, pow_add, Equiv.Perm.mul_apply]
    have hv : v - t₀ + t₀ = v := sub_add_cancel v t₀
    rw [hv] at hstep
    exact hstep.symm

theorem pOrbit_disjoint_of_not_mem {n p : ℕ} [NeZero p] {τ : Equiv.Perm (Fin n)}
    (hτ : τ ^ p = 1) {x y : Fin n} (hy : y ∉ pOrbit p τ x) :
    Disjoint (pOrbit p τ x) (pOrbit p τ y) := by
  rw [Finset.disjoint_left]
  intro z hzx hzy
  apply hy
  rw [← pOrbit_eq_of_mem hτ hzx, pOrbit_eq_of_mem hτ hzy]
  exact mem_pOrbit_self τ y

/-- If `τ ^ p = 1` with `p` prime on `Fin n`, then `p ∣ n - (fixSet τ).card`. -/
theorem prime_dvd_sub_card_fixSet {n p : ℕ} {τ : Equiv.Perm (Fin n)}
    (hp : Nat.Prime p) (hτ : τ ^ p = 1) :
    p ∣ n - (fixSet τ).card := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hsdiff_card : ((Finset.univ : Finset (Fin n)) \ fixSet τ).card = n - (fixSet τ).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  rw [← hsdiff_card]
  suffices hclosed : ∀ (k : ℕ) (A : Finset (Fin n)),
      A.card = k → A ⊆ (Finset.univ : Finset (Fin n)) \ fixSet τ →
      (∀ x ∈ A, pOrbit p τ x ⊆ A) → p ∣ A.card by
    exact hclosed _ _ rfl Finset.Subset.rfl fun x hx => by
      intro y hy
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hy
      have hx' : x ∉ fixSet τ := (Finset.mem_sdiff.mp hx).2
      exact pOrbit_subset_sdiff_fixSet hτ hx' (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro A hcard hsub hcl
    by_cases hne : A.Nonempty
    · obtain ⟨x, hxA⟩ := hne
      have hx_not_fix : x ∉ fixSet τ := (Finset.mem_sdiff.mp (hsub hxA)).2
      have horb_sub : pOrbit p τ x ⊆ A := hcl x hxA
      have hcard_orb : (pOrbit p τ x).card = p := card_pOrbit hp hτ hx_not_fix
      have hlt : (A \ pOrbit p τ x).card < k := by
        have := Finset.card_sdiff_add_card_eq_card horb_sub
        have hp_pos : 0 < p := hp.pos
        omega
      have hrest_closed : ∀ y ∈ A \ pOrbit p τ x, pOrbit p τ y ⊆ A \ pOrbit p τ x := by
        intro y hy z hz
        rw [Finset.mem_sdiff] at hy ⊢
        refine ⟨hcl y hy.1 hz, fun hzx => hy.2 ?_⟩
        rw [← pOrbit_eq_of_mem hτ hzx, pOrbit_eq_of_mem hτ hz]
        exact mem_pOrbit_self τ y
      have hdvd_rest : p ∣ (A \ pOrbit p τ x).card :=
        ih _ hlt _ rfl ((Finset.sdiff_subset).trans hsub) hrest_closed
      rw [← Finset.card_sdiff_add_card_eq_card horb_sub, hcard_orb]
      exact dvd_add hdvd_rest (dvd_refl p)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact dvd_zero p

/-! ## Section 3: Odd-prime self-autotopism transversal theorem (`p = n`) -/

/-- When `p` is prime and `τ ^ p = 1` with `τ ≠ 1` on `Fin p`, `τ` has no fixed points, so
`t : ZMod p ↦ (τ ^ t.val) x₀` is a bijection `ZMod p ≃ Fin p` for every `x₀ : Fin p`. -/
noncomputable def zmodEquivOfPrimeCycle {p : ℕ} [NeZero p] {τ : Equiv.Perm (Fin p)}
    (hp : Nat.Prime p) (hτ : τ ^ p = 1) (hne : τ ≠ 1) (x₀ : Fin p) :
    ZMod p ≃ Fin p := by
  have hx₀_not_fix : x₀ ∉ fixSet τ := by
    have hlt : (fixSet τ).card < p := by
      by_contra hge
      have heq : fixSet τ = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp; omega)
      exact hne ((fixSet_eq_univ_iff τ).mp heq)
    have hdvd := prime_dvd_sub_card_fixSet hp hτ
    have hsub_eq : p - (fixSet τ).card = p := by
      rcases hdvd with ⟨q, hq⟩
      have hq_pos : 1 ≤ q := by
        by_contra hq0
        have : q = 0 := by omega
        subst this
        omega
      have hq1 : q = 1 := by
        by_contra hq2
        have : 2 * p ≤ p * q := by
          rw [mul_comm 2 p]
          exact Nat.mul_le_mul_left p (by omega)
        omega
      subst hq1
      omega
    have hcard0 : (fixSet τ).card = 0 := by omega
    rw [Finset.card_eq_zero.mp hcard0]
    simp
  have hinj : Function.Injective (fun t : ZMod p => (τ ^ t.val) x₀) :=
    pOrbit_map_inj hp hτ hx₀_not_fix
  have hbij : Function.Bijective (fun t : ZMod p => (τ ^ t.val) x₀) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by rw [ZMod.card, Fintype.card_fin]⟩
  exact Equiv.ofBijective _ hbij

theorem zmodEquivOfPrimeCycle_apply {p : ℕ} [NeZero p] {τ : Equiv.Perm (Fin p)}
    (hp : Nat.Prime p) (hτ : τ ^ p = 1) (hne : τ ≠ 1) (x₀ : Fin p) (t : ZMod p) :
    zmodEquivOfPrimeCycle hp hτ hne x₀ t = (τ ^ t.val) x₀ :=
  rfl

/-- Explicit multiplication-by-`2` equivalence on `ZMod p` when `Odd p`. -/
def mulTwoZModEquiv {p : ℕ} [NeZero p] (hOdd : Odd p) : ZMod p ≃ ZMod p :=
  let k : ℕ := p / 2
  have hinv : ((2 : ZMod p)) * ((k + 1 : ℕ) : ZMod p) = 1 := by
    have hk : 2 * (k + 1) = p + 1 := by
      rcases hOdd with ⟨m, hm⟩
      omega
    have hcast : (2 : ZMod p) * ((k + 1 : ℕ) : ZMod p) = ((2 * (k + 1) : ℕ) : ZMod p) := by
      push_cast; ring
    rw [hcast, hk]
    push_cast
    rw [ZMod.natCast_self, zero_add]
  { toFun := fun t => 2 * t
    invFun := fun t => ((k + 1 : ℕ) : ZMod p) * t
    left_inv := fun t => by
      calc ((k + 1 : ℕ) : ZMod p) * (2 * t)
          = ((2 : ZMod p) * ((k + 1 : ℕ) : ZMod p)) * t := by ring
        _ = 1 * t := by rw [hinv]
        _ = t := one_mul t
    right_inv := fun t => by
      calc (2 : ZMod p) * (((k + 1 : ℕ) : ZMod p) * t)
          = ((2 : ZMod p) * ((k + 1 : ℕ) : ZMod p)) * t := by ring
        _ = 1 * t := by rw [hinv]
        _ = t := one_mul t }

/-- **Odd-Prime Self-Autotopism Transversal Theorem:** Every Latin square `L` of odd prime order `p`
admitting a nontrivial autotopism `(α, β, γ)` with `α ^ p = 1`, `β ^ p = 1`, `γ ^ p = 1`
possesses a full transversal. -/
theorem transversal_of_odd_prime_self_autotopism {p : ℕ} {L : Fin p → Fin p → Fin p}
    (hL : IsLatinSquare L) (hp : Nat.Prime p) (hOdd : Odd p)
    {α β γ : Equiv.Perm (Fin p)} (hAuto : IsAutotopism L α β γ)
    (hα : α ^ p = 1) (hβ : β ^ p = 1) (hγ : γ ^ p = 1)
    (hNontriv : α ≠ 1 ∨ β ≠ 1 ∨ γ ≠ 1) :
    HasTransversal L := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let x₀ : Fin p := ⟨0, hp.pos⟩
  by_cases hα1 : α = 1 <;> by_cases hβ1 : β = 1 <;> by_cases hγ1 : γ = 1
  · exfalso
    rcases hNontriv with h | h | h <;> contradiction
  · exfalso
    apply hγ1
    refine Equiv.Perm.ext fun s => ?_
    obtain ⟨j, hj⟩ := (hL.1 x₀).2 s
    have := hAuto x₀ j
    rw [hα1, hβ1, Equiv.Perm.one_apply, Equiv.Perm.one_apply, hj] at this
    simpa using this.symm
  · exfalso
    apply hβ1
    refine Equiv.Perm.ext fun j => ?_
    have := hAuto x₀ j
    rw [hα1, hγ1, Equiv.Perm.one_apply, Equiv.Perm.one_apply] at this
    simpa using (hL.1 x₀).1 this
  · let eβ : ZMod p ≃ Fin p := zmodEquivOfPrimeCycle hp hβ hβ1 x₀
    let eγ : ZMod p ≃ Fin p := zmodEquivOfPrimeCycle hp hγ hγ1 (L x₀ x₀)
    let eCol0 : Fin p ≃ Fin p := Equiv.ofBijective (fun i => L i x₀) (hL.2 x₀)
    let tOf : Fin p ≃ ZMod p := eCol0.trans eγ.symm
    let c : Fin p ≃ Fin p := tOf.trans eβ
    refine ⟨c, c.bijective, ?_⟩
    have hsym_eq : (fun i : Fin p => L i (c i)) =
        eγ ∘ (mulTwoZModEquiv hOdd) ∘ tOf := by
      funext i
      simp only [Function.comp_apply]
      have h1 : c i = (β ^ (tOf i).val) x₀ := rfl
      have h2 : L i ((β ^ (tOf i).val) x₀) = (γ ^ (tOf i).val) (L i x₀) := by
        have := autotopism_pow hAuto (tOf i).val i x₀
        rwa [hα1, one_pow, Equiv.Perm.one_apply] at this
      have h3 : L i x₀ = (γ ^ (tOf i).val) (L x₀ x₀) := by
        have : eγ (tOf i) = L i x₀ := Equiv.apply_symm_apply eγ (L i x₀)
        exact this.symm
      rw [h1, h2, h3, ← Equiv.Perm.mul_apply, ← pow_add, ← pow_mod_eq_pow hγ,
        ← ZMod.val_add, ← two_mul]
      rfl
    rw [hsym_eq]
    exact (eγ.bijective.comp (mulTwoZModEquiv hOdd).bijective).comp tOf.bijective
  · exfalso
    apply hα1
    refine Equiv.Perm.ext fun i => ?_
    have := hAuto i x₀
    rw [hβ1, hγ1, Equiv.Perm.one_apply, Equiv.Perm.one_apply] at this
    simpa using (hL.2 x₀).1 this
  · let eα : ZMod p ≃ Fin p := zmodEquivOfPrimeCycle hp hα hα1 x₀
    let eγ : ZMod p ≃ Fin p := zmodEquivOfPrimeCycle hp hγ hγ1 (L x₀ x₀)
    let eRow0 : Fin p ≃ Fin p := Equiv.ofBijective (L x₀) (hL.1 x₀)
    let tOf : Fin p ≃ ZMod p := eRow0.trans eγ.symm
    let rowOf : Fin p ≃ Fin p := tOf.trans eα
    let c : Fin p ≃ Fin p := rowOf.symm
    refine ⟨c, c.bijective, ?_⟩
    have hsym_comp : (fun j : Fin p => L (rowOf j) j) =
        eγ ∘ (mulTwoZModEquiv hOdd) ∘ tOf := by
      funext j
      simp only [Function.comp_apply]
      have h1 : rowOf j = (α ^ (tOf j).val) x₀ := rfl
      have h2 : L ((α ^ (tOf j).val) x₀) j = (γ ^ (tOf j).val) (L x₀ j) := by
        have := autotopism_pow hAuto (tOf j).val x₀ j
        rwa [hβ1, one_pow, Equiv.Perm.one_apply] at this
      have h3 : L x₀ j = (γ ^ (tOf j).val) (L x₀ x₀) := by
        have : eγ (tOf j) = L x₀ j := Equiv.apply_symm_apply eγ (L x₀ j)
        exact this.symm
      rw [h1, h2, h3, ← Equiv.Perm.mul_apply, ← pow_add, ← pow_mod_eq_pow hγ,
        ← ZMod.val_add, ← two_mul]
      rfl
    have hsym_eq : (fun i : Fin p => L i (c i)) =
        (fun j : Fin p => L (rowOf j) j) ∘ rowOf.symm := by
      funext i
      simp only [Function.comp_apply, c, Equiv.apply_symm_apply]
    rw [hsym_eq, hsym_comp]
    exact (((eγ.bijective.comp (mulTwoZModEquiv hOdd).bijective).comp tOf.bijective).comp
      rowOf.symm.bijective)
  · let eα : ZMod p ≃ Fin p := zmodEquivOfPrimeCycle hp hα hα1 x₀
    let eβ : ZMod p ≃ Fin p := zmodEquivOfPrimeCycle hp hβ hβ1 x₀
    let eRow0 : Fin p ≃ Fin p := Equiv.ofBijective (L x₀) (hL.1 x₀)
    let c : Fin p ≃ Fin p := eα.symm.trans ((mulTwoZModEquiv hOdd).trans eβ)
    refine ⟨c, c.bijective, ?_⟩
    have hsym_comp : (fun t : ZMod p => L (eα t) (c (eα t))) = eRow0 ∘ eβ := by
      funext t
      simp only [Function.comp_apply, c, Equiv.trans_apply, Equiv.symm_apply_apply]
      have heα : eα t = (α ^ t.val) x₀ := rfl
      have heβ : eβ (mulTwoZModEquiv hOdd t) = (β ^ (mulTwoZModEquiv hOdd t).val) x₀ := rfl
      have heRow : eRow0 (eβ t) = L x₀ ((β ^ t.val) x₀) := rfl
      rw [heα, heβ, heRow]
      have hmul2 : (mulTwoZModEquiv hOdd t).val = (t + t).val := by
        change (2 * t).val = (t + t).val
        rw [two_mul]
      rw [hmul2]
      have hβ2 : (β ^ (t + t).val) x₀ = (β ^ t.val) ((β ^ t.val) x₀) := by
        rw [ZMod.val_add, pow_mod_eq_pow hβ, pow_add, Equiv.Perm.mul_apply]
      rw [hβ2, autotopism_pow hAuto t.val x₀ ((β ^ t.val) x₀), hγ1, one_pow,
        Equiv.Perm.one_apply]
    have hsym_eq : (fun i : Fin p => L i (c i)) =
        (fun t : ZMod p => L (eα t) (c (eα t))) ∘ eα.symm := by
      funext i
      simp only [Function.comp_apply, Equiv.apply_symm_apply]
    rw [hsym_eq, hsym_comp]
    exact (eRow0.bijective.comp eβ.bijective).comp eα.symm.bijective
  · let eα : ZMod p ≃ Fin p := zmodEquivOfPrimeCycle hp hα hα1 x₀
    let eβ : ZMod p ≃ Fin p := zmodEquivOfPrimeCycle hp hβ hβ1 x₀
    let eγ : ZMod p ≃ Fin p := zmodEquivOfPrimeCycle hp hγ hγ1 (L x₀ x₀)
    let c : Fin p ≃ Fin p := eα.symm.trans eβ
    refine ⟨c, c.bijective, ?_⟩
    have hsym_comp : (fun t : ZMod p => L (eα t) (c (eα t))) = eγ := by
      funext t
      simp only [c, Equiv.trans_apply, Equiv.symm_apply_apply]
      exact autotopism_pow hAuto t.val x₀ x₀
    have hsym_eq : (fun i : Fin p => L i (c i)) =
        (fun t : ZMod p => L (eα t) (c (eα t))) ∘ eα.symm := by
      funext i
      simp only [Function.comp_apply, Equiv.apply_symm_apply]
    rw [hsym_eq, hsym_comp]
    exact eγ.bijective.comp eα.symm.bijective

/-! ## Section 4: Fixed-point Latin subsquares when `p ∤ n` and 1-moving-cycle extension -/

/-- Whenever `p` is prime, `p ∤ n`, and `(α, β, γ)` is a nontrivial order-`p` autotopism of a
Latin square `L` of order `n`, none of `α, β, γ` is the identity, their fixed sets
`(fixSet α, fixSet β, fixSet γ)` form a nonempty proper Latin subsquare, and their common
cardinality `f'` satisfies `1 ≤ f'`, `f' < n`, `2 * f' ≤ n`, and `p ∣ n - f'`. -/
theorem autotopism_fixed_subsquare_of_not_dvd {n p : ℕ} {L : Fin n → Fin n → Fin n}
    (hL : IsLatinSquare L) (hp : Nat.Prime p) (hndvd : ¬ (p ∣ n))
    {α β γ : Equiv.Perm (Fin n)} (hAuto : IsAutotopism L α β γ)
    (hα : α ^ p = 1) (hβ : β ^ p = 1) (hγ : γ ^ p = 1)
    (hNontriv : α ≠ 1 ∨ β ≠ 1 ∨ γ ≠ 1) :
    α ≠ 1 ∧ β ≠ 1 ∧ γ ≠ 1 ∧
      IsLatinSubsquare L (fixSet α) (fixSet β) (fixSet γ) ∧
      1 ≤ (fixSet α).card ∧ (fixSet α).card < n ∧
      2 * (fixSet α).card ≤ n ∧ p ∣ n - (fixSet α).card := by
  have hdvdα := prime_dvd_sub_card_fixSet hp hα
  have hdvdβ := prime_dvd_sub_card_fixSet hp hβ
  have hdvdγ := prime_dvd_sub_card_fixSet hp hγ
  have hpos_fix : ∀ {τ : Equiv.Perm (Fin n)}, p ∣ n - (fixSet τ).card → 1 ≤ (fixSet τ).card := by
    intro τ hdvd
    by_contra h0
    have hc0 : (fixSet τ).card = 0 := by omega
    rw [hc0, Nat.sub_zero] at hdvd
    exact hndvd hdvd
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (hpos_fix hdvdα)
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (hpos_fix hdvdβ)
  have hi₀_fix : α i₀ = i₀ := (mem_fixSet α i₀).mp hi₀
  have hj₀_fix : β j₀ = j₀ := (mem_fixSet β j₀).mp hj₀
  have hα_ne : α ≠ 1 := by
    intro h1
    have hγ1 : γ = 1 := by
      refine Equiv.Perm.ext fun s => ?_
      obtain ⟨i, hi⟩ := (hL.2 j₀).2 s
      dsimp at hi
      have := hAuto i j₀
      rw [h1, Equiv.Perm.one_apply, hj₀_fix, hi] at this
      simpa using this.symm
    have hβ1 : β = 1 := by
      refine Equiv.Perm.ext fun j => ?_
      have := hAuto i₀ j
      rw [h1, hγ1, Equiv.Perm.one_apply, Equiv.Perm.one_apply] at this
      simpa using (hL.1 i₀).1 this
    rcases hNontriv with h | h | h <;> contradiction
  have hβ_ne : β ≠ 1 := by
    intro h1
    have hγ1 : γ = 1 := by
      refine Equiv.Perm.ext fun s => ?_
      obtain ⟨j, hj⟩ := (hL.1 i₀).2 s
      have := hAuto i₀ j
      rw [hi₀_fix, h1, Equiv.Perm.one_apply, hj] at this
      simpa using this.symm
    have hα1 : α = 1 := by
      refine Equiv.Perm.ext fun i => ?_
      have := hAuto i j₀
      rw [hj₀_fix, hγ1, Equiv.Perm.one_apply] at this
      simpa using (hL.2 j₀).1 this
    exact hα_ne hα1
  have hγ_ne : γ ≠ 1 := by
    intro h1
    have hβ1 : β = 1 := by
      refine Equiv.Perm.ext fun j => ?_
      have := hAuto i₀ j
      rw [hi₀_fix, h1, Equiv.Perm.one_apply] at this
      simpa using (hL.1 i₀).1 this
    exact hβ_ne hβ1
  have hmap_fix : ∀ i ∈ fixSet α, ∀ j ∈ fixSet β, L i j ∈ fixSet γ := by
    intro i hi j hj
    rw [mem_fixSet] at hi hj ⊢
    rw [← hAuto i j, hi, hj]
  have hcard_βγ : (fixSet β).card = (fixSet γ).card := by
    have hinj : ((fixSet β).image (L i₀)).card = (fixSet β).card :=
      Finset.card_image_of_injective _ (hL.1 i₀).1
    have hsub : (fixSet β).image (L i₀) ⊆ fixSet γ := by
      intro s hs
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
      exact hmap_fix i₀ hi₀ j hj
    have hsup : fixSet γ ⊆ (fixSet β).image (L i₀) := by
      intro s hs
      obtain ⟨j, hj⟩ := (hL.1 i₀).2 s
      refine Finset.mem_image.mpr ⟨j, ?_, hj⟩
      rw [mem_fixSet] at hs ⊢
      have := hAuto i₀ j
      rw [hi₀_fix, hj, hs, ← hj] at this
      exact (hL.1 i₀).1 this
    have heq := Finset.Subset.antisymm hsub hsup
    rw [← hinj, heq]
  have hcard_αγ : (fixSet α).card = (fixSet γ).card := by
    have hinj : ((fixSet α).image (fun i => L i j₀)).card = (fixSet α).card :=
      Finset.card_image_of_injective _ (hL.2 j₀).1
    have hsub : (fixSet α).image (fun i => L i j₀) ⊆ fixSet γ := by
      intro s hs
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
      exact hmap_fix i hi j₀ hj₀
    have hsup : fixSet γ ⊆ (fixSet α).image (fun i => L i j₀) := by
      intro s hs
      obtain ⟨i, hi⟩ := (hL.2 j₀).2 s
      dsimp at hi
      refine Finset.mem_image.mpr ⟨i, ?_, hi⟩
      rw [mem_fixSet] at hs ⊢
      have := hAuto i j₀
      rw [hj₀_fix, hi, hs, ← hi] at this
      exact (hL.2 j₀).1 this
    have heq := Finset.Subset.antisymm hsub hsup
    rw [← hinj, heq]
  have hSub : IsLatinSubsquare L (fixSet α) (fixSet β) (fixSet γ) :=
    ⟨hcard_αγ.trans hcard_βγ.symm, hcard_βγ, hmap_fix⟩
  have hlt_n : (fixSet α).card < n := by
    by_contra hge
    have heq : fixSet α = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp; omega)
    exact hα_ne ((fixSet_eq_univ_iff α).mp heq)
  exact ⟨hα_ne, hβ_ne, hγ_ne, hSub, hpos_fix hdvdα, hlt_n,
    two_mul_card_le_of_subsquare hL hSub hlt_n, hdvdα⟩

/-- Helper gluing a subsquare transversal on `(R, C, S)` with an outside bijection on `(Rᶜ, Cᶜ, Sᶜ)`. -/
private theorem hasTransversal_of_subsquare_and_outside_bij {n : ℕ} {L : Fin n → Fin n → Fin n}
    {R C S : Finset (Fin n)} (hSubT : SubsquareHasTransversal L R C S)
    (c_out : Fin n → Fin n)
    (hBijOutC : Set.BijOn c_out (((Finset.univ : Finset (Fin n)) \ R : Finset (Fin n)) : Set (Fin n))
      (((Finset.univ : Finset (Fin n)) \ C : Finset (Fin n)) : Set (Fin n)))
    (hBijOutS : Set.BijOn (fun i => L i (c_out i))
      (((Finset.univ : Finset (Fin n)) \ R : Finset (Fin n)) : Set (Fin n))
      (((Finset.univ : Finset (Fin n)) \ S : Finset (Fin n)) : Set (Fin n))) :
    HasTransversal L := by
  classical
  obtain ⟨c_in, hBijInC, hBijInS⟩ := hSubT
  let c : Fin n → Fin n := fun i => if i ∈ R then c_in i else c_out i
  have hmem_sdiff : ∀ (A : Finset (Fin n)) (x : Fin n),
      x ∈ ((Finset.univ \ A : Finset (Fin n)) : Set (Fin n)) ↔ x ∉ A := by
    intro A x
    simp
  refine ⟨c, Finite.injective_iff_bijective.mp ?_, Finite.injective_iff_bijective.mp ?_⟩
  · intro i₁ i₂ heq
    by_cases h1 : i₁ ∈ R <;> by_cases h2 : i₂ ∈ R
    · simp only [c, h1, h2, ↓reduceIte] at heq
      exact hBijInC.injOn h1 h2 heq
    · exfalso
      simp only [c, h1, h2, ↓reduceIte] at heq
      have h1C : c_in i₁ ∈ C := hBijInC.mapsTo h1
      have h2C : c_out i₂ ∉ C := (hmem_sdiff C _).mp (hBijOutC.mapsTo ((hmem_sdiff R _).mpr h2))
      exact h2C (heq ▸ h1C)
    · exfalso
      simp only [c, h1, h2, ↓reduceIte] at heq
      have h1C : c_out i₁ ∉ C := (hmem_sdiff C _).mp (hBijOutC.mapsTo ((hmem_sdiff R _).mpr h1))
      have h2C : c_in i₂ ∈ C := hBijInC.mapsTo h2
      exact h1C (heq.symm ▸ h2C)
    · simp only [c, h1, h2, ↓reduceIte] at heq
      exact hBijOutC.injOn ((hmem_sdiff R _).mpr h1) ((hmem_sdiff R _).mpr h2) heq
  · intro i₁ i₂ heq
    dsimp at heq
    by_cases h1 : i₁ ∈ R <;> by_cases h2 : i₂ ∈ R
    · simp only [c, h1, h2, ↓reduceIte] at heq
      exact hBijInS.injOn h1 h2 heq
    · exfalso
      simp only [c, h1, h2, ↓reduceIte] at heq
      have h1S : L i₁ (c_in i₁) ∈ S := hBijInS.mapsTo h1
      have h2S : L i₂ (c_out i₂) ∉ S :=
        (hmem_sdiff S _).mp (hBijOutS.mapsTo ((hmem_sdiff R _).mpr h2))
      exact h2S (heq ▸ h1S)
    · exfalso
      simp only [c, h1, h2, ↓reduceIte] at heq
      have h1S : L i₁ (c_out i₁) ∉ S :=
        (hmem_sdiff S _).mp (hBijOutS.mapsTo ((hmem_sdiff R _).mpr h1))
      have h2S : L i₂ (c_in i₂) ∈ S := hBijInS.mapsTo h2
      exact h1S (heq.symm ▸ h2S)
    · simp only [c, h1, h2, ↓reduceIte] at heq
      exact hBijOutS.injOn ((hmem_sdiff R _).mpr h1) ((hmem_sdiff R _).mpr h2) heq

/-- **1-Moving-Cycle Prime-Order Autotopism Transversal Extension (`n = p + f`):**
For any prime `p` and `1 ≤ f < p`, every Latin square `L` of order `n = p + f` admitting a
nontrivial order-`p` autotopism `(α, β, γ)` whose fixed subsquare `(fixSet α, fixSet β, fixSet γ)`
has a transversal possesses a full transversal. -/
theorem transversal_of_prime_autotopism_one_moving_cycle {n p f : ℕ}
    {L : Fin n → Fin n → Fin n} (hL : IsLatinSquare L)
    (hp : Nat.Prime p) (hf_pos : 1 ≤ f) (hf_lt : f < p) (hn : n = p + f)
    {α β γ : Equiv.Perm (Fin n)} (hAuto : IsAutotopism L α β γ)
    (hα : α ^ p = 1) (hβ : β ^ p = 1) (hγ : γ ^ p = 1)
    (hNontriv : α ≠ 1 ∨ β ≠ 1 ∨ γ ≠ 1)
    (hSubT : SubsquareHasTransversal L (fixSet α) (fixSet β) (fixSet γ)) :
    HasTransversal L := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have hndvd : ¬ (p ∣ n) := by
    rintro ⟨q, hq⟩
    have : n % p = 0 := by rw [hq, Nat.mul_mod_right]
    have : n % p = f := by rw [hn, Nat.add_mod_left, Nat.mod_eq_of_lt hf_lt]
    omega
  obtain ⟨_, _, _, hSub, _, _, _, hdvd_sub⟩ :=
    autotopism_fixed_subsquare_of_not_dvd hL hp hndvd hAuto hα hβ hγ hNontriv
  have hcard_fix : (fixSet α).card = f := by
    rcases hdvd_sub with ⟨q, hq⟩
    have hq_pos : 1 ≤ q := by
      by_contra hq0
      have : q = 0 := by omega
      subst this; omega
    have hq1 : q = 1 := by
      by_contra hq2
      have : 2 * p ≤ p * q := by
        rw [mul_comm 2 p]
        exact Nat.mul_le_mul_left p (by omega)
      omega
    subst hq1
    omega
  have hcard_movα : ((Finset.univ : Finset (Fin n)) \ fixSet α).card = p := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcard_fix]
    omega
  have hcard_movβ : ((Finset.univ : Finset (Fin n)) \ fixSet β).card = p := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      ← hSub.1, hcard_fix]
    omega
  have hcard_movγ : ((Finset.univ : Finset (Fin n)) \ fixSet γ).card = p := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      ← hSub.2.1, ← hSub.1, hcard_fix]
    omega
  obtain ⟨i₁, hi₁_mem⟩ := Finset.card_pos.mp (by rw [hcard_movα]; exact hp.pos)
  have hi₁ : i₁ ∉ fixSet α := (Finset.mem_sdiff.mp hi₁_mem).2
  have hout_pos : 0 < (Finset.univ.filter fun j : Fin n =>
      j ∉ fixSet β ∧ L i₁ j ∉ fixSet γ).card := by
    rw [card_outside_cols_eq hL hSub hi₁, hcard_fix]
    omega
  obtain ⟨j₁, hj₁_filt⟩ := Finset.card_pos.mp hout_pos
  have hj₁ : j₁ ∉ fixSet β := (Finset.mem_filter.mp hj₁_filt).2.1
  have hs₁ : L i₁ j₁ ∉ fixSet γ := (Finset.mem_filter.mp hj₁_filt).2.2
  have horbα : pOrbit p α i₁ = (Finset.univ : Finset (Fin n)) \ fixSet α :=
    Finset.eq_of_subset_of_card_le (pOrbit_subset_sdiff_fixSet hα hi₁)
      (by rw [hcard_movα, card_pOrbit hp hα hi₁])
  have horbβ : pOrbit p β j₁ = (Finset.univ : Finset (Fin n)) \ fixSet β :=
    Finset.eq_of_subset_of_card_le (pOrbit_subset_sdiff_fixSet hβ hj₁)
      (by rw [hcard_movβ, card_pOrbit hp hβ hj₁])
  have horbγ : pOrbit p γ (L i₁ j₁) = (Finset.univ : Finset (Fin n)) \ fixSet γ :=
    Finset.eq_of_subset_of_card_le (pOrbit_subset_sdiff_fixSet hγ hs₁)
      (by rw [hcard_movγ, card_pOrbit hp hγ hs₁])
  have hex_t : ∀ i : Fin n, i ∉ fixSet α → ∃ t : ZMod p, (α ^ t.val) i₁ = i := by
    intro i hi
    have himem : i ∈ pOrbit p α i₁ := by
      rw [horbα, Finset.mem_sdiff]
      exact ⟨Finset.mem_univ _, hi⟩
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp himem
    exact ⟨t, ht⟩
  let tOf : ∀ i : Fin n, i ∉ fixSet α → ZMod p := fun i hi => Classical.choose (hex_t i hi)
  have htOf_spec : ∀ (i : Fin n) (hi : i ∉ fixSet α), (α ^ (tOf i hi).val) i₁ = i :=
    fun i hi => Classical.choose_spec (hex_t i hi)
  let c_out : Fin n → Fin n := fun i =>
    if hi : i ∈ fixSet α then j₁ else (β ^ (tOf i hi).val) j₁
  have hL_c_out : ∀ (i : Fin n) (hi : i ∉ fixSet α),
      L i (c_out i) = (γ ^ (tOf i hi).val) (L i₁ j₁) := by
    intro i hi
    have hc : c_out i = (β ^ (tOf i hi).val) j₁ := by simp only [c_out, hi, ↓reduceDIte]
    have hrow : L i ((β ^ (tOf i hi).val) j₁) =
        L ((α ^ (tOf i hi).val) i₁) ((β ^ (tOf i hi).val) j₁) :=
      congrFun (congrArg L (htOf_spec i hi).symm) _
    rw [hc, hrow, autotopism_pow hAuto (tOf i hi).val i₁ j₁]
  refine hasTransversal_of_subsquare_and_outside_bij hSubT c_out ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩
  · intro i hi
    have hi' : i ∉ fixSet α := (Finset.mem_sdiff.mp hi).2
    simp only [c_out, hi', ↓reduceDIte, ← horbβ]
    exact Finset.mem_image.mpr ⟨tOf i hi', Finset.mem_univ _, rfl⟩
  · intro iₐ hia i_b hib heq
    have hia' : iₐ ∉ fixSet α := (Finset.mem_sdiff.mp hia).2
    have hib' : i_b ∉ fixSet α := (Finset.mem_sdiff.mp hib).2
    simp only [c_out, hia', hib', ↓reduceDIte] at heq
    have hteq : tOf iₐ hia' = tOf i_b hib' := pOrbit_map_inj hp hβ hj₁ heq
    rw [← htOf_spec iₐ hia', ← htOf_spec i_b hib', hteq]
  · intro j hj
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (horbβ.symm ▸ hj)
    have hi_mem : (α ^ t.val) i₁ ∈ (Finset.univ : Finset (Fin n)) \ fixSet α := by
      rw [← horbα]
      exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩
    have hi' : (α ^ t.val) i₁ ∉ fixSet α := (Finset.mem_sdiff.mp hi_mem).2
    refine ⟨(α ^ t.val) i₁, hi_mem, ?_⟩
    simp only [c_out, hi', ↓reduceDIte]
    have hteq : tOf ((α ^ t.val) i₁) hi' = t :=
      pOrbit_map_inj hp hα hi₁ (htOf_spec ((α ^ t.val) i₁) hi')
    rw [hteq]
  · intro i hi
    have hi' : i ∉ fixSet α := (Finset.mem_sdiff.mp hi).2
    dsimp
    rw [hL_c_out i hi', ← horbγ]
    exact Finset.mem_image.mpr ⟨tOf i hi', Finset.mem_univ _, rfl⟩
  · intro iₐ hia i_b hib heq
    have hia' : iₐ ∉ fixSet α := (Finset.mem_sdiff.mp hia).2
    have hib' : i_b ∉ fixSet α := (Finset.mem_sdiff.mp hib).2
    dsimp at heq
    rw [hL_c_out iₐ hia', hL_c_out i_b hib'] at heq
    have hteq : tOf iₐ hia' = tOf i_b hib' := pOrbit_map_inj hp hγ hs₁ heq
    rw [← htOf_spec iₐ hia', ← htOf_spec i_b hib', hteq]
  · intro s hs
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (horbγ.symm ▸ hs)
    have hi_mem : (α ^ t.val) i₁ ∈ (Finset.univ : Finset (Fin n)) \ fixSet α := by
      rw [← horbα]
      exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩
    have hi' : (α ^ t.val) i₁ ∉ fixSet α := (Finset.mem_sdiff.mp hi_mem).2
    refine ⟨(α ^ t.val) i₁, hi_mem, ?_⟩
    dsimp
    have hteq : tOf ((α ^ t.val) i₁) hi' = t :=
      pOrbit_map_inj hp hα hi₁ (htOf_spec ((α ^ t.val) i₁) hi')
    rw [hL_c_out ((α ^ t.val) i₁) hi', hteq]

/-! ## Section 5: `2 × 2 × 2` odd-regular complementary triples and 2-moving-cycles extension -/

/-- **`2 × 2 × 2` Odd-Regular Complementary-Triple Lemma:** Let `w : Bool → Bool → Bool → ℕ` be a
`2 × 2 × 2` nonnegative integer tensor such that all six `2 × 2` axis-aligned plane sums equal the
same odd integer `d`. Then there exist `a b c : Bool` with `0 < w a b c` and
`0 < w (!a) (!b) (!c)`. -/
theorem two_by_two_by_two_odd_regular_complementary_pair (w : Bool → Bool → Bool → ℕ) (d : ℕ)
    (hOdd : Odd d)
    (hRow : ∀ a : Bool, (∑ b : Bool, ∑ c : Bool, w a b c) = d)
    (hCol : ∀ b : Bool, (∑ a : Bool, ∑ c : Bool, w a b c) = d)
    (hSym : ∀ c : Bool, (∑ a : Bool, ∑ b : Bool, w a b c) = d) :
    ∃ a b c : Bool, 0 < w a b c ∧ 0 < w (!a) (!b) (!c) := by
  by_contra hnone
  have hpair : ∀ a b c : Bool, w a b c = 0 ∨ w (!a) (!b) (!c) = 0 := by
    intro a b c
    by_cases h0 : w a b c = 0
    · exact Or.inl h0
    · refine Or.inr ?_
      by_contra h1
      exact hnone ⟨a, b, c, Nat.pos_of_ne_zero h0, Nat.pos_of_ne_zero h1⟩
  have hr0 := hRow false; have hr1 := hRow true
  have hc0 := hCol false; have hc1 := hCol true
  have hs0 := hSym false; have hs1 := hSym true
  simp only [Fintype.sum_bool] at hr0 hr1 hc0 hc1 hs0 hs1
  rcases hOdd with ⟨k, rfl⟩
  rcases hpair false false false with h000 | h111 <;>
    rcases hpair false false true with h001 | h110 <;>
    rcases hpair false true false with h010 | h101 <;>
    rcases hpair false true true with h011 | h100 <;>
    (try simp only [Bool.not_false, Bool.not_true] at *) <;>
    omega

/-- Decomposition of `(Finset.univ \ fixSet τ)` into two disjoint `p`-orbits when its cardinality
is `2 * p`. -/
private theorem exists_two_orbit_partition {n p : ℕ} [NeZero p] {τ : Equiv.Perm (Fin n)}
    (hp : Nat.Prime p) (hτ : τ ^ p = 1)
    (hcard : ((Finset.univ : Finset (Fin n)) \ fixSet τ).card = 2 * p) :
    ∃ x : Bool → Fin n,
      (∀ a : Bool, x a ∉ fixSet τ) ∧
      Disjoint (pOrbit p τ (x false)) (pOrbit p τ (x true)) ∧
      pOrbit p τ (x false) ∪ pOrbit p τ (x true) =
        (Finset.univ : Finset (Fin n)) \ fixSet τ := by
  obtain ⟨x₀, hx₀_mem⟩ := Finset.card_pos.mp (by rw [hcard]; have := hp.pos; omega)
  have hx₀ : x₀ ∉ fixSet τ := (Finset.mem_sdiff.mp hx₀_mem).2
  let O₀ : Finset (Fin n) := pOrbit p τ x₀
  have hO₀_sub : O₀ ⊆ (Finset.univ : Finset (Fin n)) \ fixSet τ :=
    pOrbit_subset_sdiff_fixSet hτ hx₀
  have hO₀_card : O₀.card = p := card_pOrbit hp hτ hx₀
  have hsdiff_card : (((Finset.univ : Finset (Fin n)) \ fixSet τ) \ O₀).card = p := by
    have := Finset.card_sdiff_add_card_eq_card hO₀_sub
    omega
  obtain ⟨x₁, hx₁_sdiff⟩ := Finset.card_pos.mp (by rw [hsdiff_card]; exact hp.pos)
  have hx₁_mem : x₁ ∈ (Finset.univ : Finset (Fin n)) \ fixSet τ := (Finset.mem_sdiff.mp hx₁_sdiff).1
  have hx₁_notO₀ : x₁ ∉ O₀ := (Finset.mem_sdiff.mp hx₁_sdiff).2
  have hx₁ : x₁ ∉ fixSet τ := (Finset.mem_sdiff.mp hx₁_mem).2
  let O₁ : Finset (Fin n) := pOrbit p τ x₁
  have hdisj : Disjoint O₀ O₁ := pOrbit_disjoint_of_not_mem hτ hx₁_notO₀
  have hO₁_sub : O₁ ⊆ ((Finset.univ : Finset (Fin n)) \ fixSet τ) \ O₀ := by
    intro y hy
    rw [Finset.mem_sdiff]
    exact ⟨pOrbit_subset_sdiff_fixSet hτ hx₁ hy, Finset.disjoint_right.mp hdisj hy⟩
  have hO₁_card : O₁.card = p := card_pOrbit hp hτ hx₁
  have hO₁_eq : O₁ = ((Finset.univ : Finset (Fin n)) \ fixSet τ) \ O₀ :=
    Finset.eq_of_subset_of_card_le hO₁_sub (by rw [hO₁_card, hsdiff_card])
  refine ⟨fun a => cond a x₁ x₀, ?_, hdisj, ?_⟩
  · intro a; cases a <;> assumption
  · simp only [Bool.cond_false, Bool.cond_true]
    change O₀ ∪ O₁ = _
    rw [hO₁_eq, Finset.union_sdiff_of_subset hO₀_sub]

/-- **2-Moving-Cycles Prime-Order Autotopism Transversal Extension (`n = 2 * p + f`):**
For any prime `p` and odd integer `f < p`, every Latin square `L` of order `n = 2 * p + f`
admitting a nontrivial order-`p` autotopism `(α, β, γ)` has fixed subsquare
`(fixSet α, fixSet β, fixSet γ)` of order `f` (with two moving `p`-cycles on each coordinate), and
if that subsquare has a transversal then so does `L`. -/
theorem transversal_of_prime_autotopism_two_moving_cycles {n p f : ℕ}
    {L : Fin n → Fin n → Fin n} (hL : IsLatinSquare L)
    (hp : Nat.Prime p) (hOddF : Odd f) (hf_lt : f < p) (hn : n = 2 * p + f)
    {α β γ : Equiv.Perm (Fin n)} (hAuto : IsAutotopism L α β γ)
    (hα : α ^ p = 1) (hβ : β ^ p = 1) (hγ : γ ^ p = 1)
    (hNontriv : α ≠ 1 ∨ β ≠ 1 ∨ γ ≠ 1)
    (hSubT : SubsquareHasTransversal L (fixSet α) (fixSet β) (fixSet γ)) :
    HasTransversal L := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have hf_pos : 1 ≤ f := hOddF.pos
  have hndvd : ¬ (p ∣ n) := by
    rintro ⟨q, hq⟩
    have : n % p = 0 := by rw [hq, Nat.mul_mod_right]
    have : n % p = f := by
      rw [hn]
      have h2p : 2 * p = p * 2 := mul_comm 2 p
      rw [h2p, Nat.mul_add_mod, Nat.mod_eq_of_lt hf_lt]
    omega
  obtain ⟨_, _, _, hSub, hf'_pos, _, h2le, hdvd_sub⟩ :=
    autotopism_fixed_subsquare_of_not_dvd hL hp hndvd hAuto hα hβ hγ hNontriv
  have hcard_fix : (fixSet α).card = f := by
    rcases hdvd_sub with ⟨q, hq⟩
    have hq_ge2 : 2 ≤ q := by
      by_contra hq1
      have : q = 0 ∨ q = 1 := by omega
      rcases this with rfl | rfl <;> omega
    have hq2 : q = 2 := by
      by_contra hq3
      have : 3 * p ≤ p * q := by
        rw [mul_comm 3 p]
        exact Nat.mul_le_mul_left p (by omega)
      omega
    subst hq2
    omega
  have hcard_movα : ((Finset.univ : Finset (Fin n)) \ fixSet α).card = 2 * p := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcard_fix]
    omega
  have hcard_movβ : ((Finset.univ : Finset (Fin n)) \ fixSet β).card = 2 * p := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      ← hSub.1, hcard_fix]
    omega
  have hcard_movγ : ((Finset.univ : Finset (Fin n)) \ fixSet γ).card = 2 * p := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      ← hSub.2.1, ← hSub.1, hcard_fix]
    omega
  obtain ⟨rRep, hrRep, hdisjR, hunionR⟩ := exists_two_orbit_partition hp hα hcard_movα
  obtain ⟨cRep, hcRep, hdisjC, hunionC⟩ := exists_two_orbit_partition hp hβ hcard_movβ
  obtain ⟨sRep, hsRep, hdisjS, hunionS⟩ := exists_two_orbit_partition hp hγ hcard_movγ
  let Rpart : Bool → Finset (Fin n) := fun a => pOrbit p α (rRep a)
  let Cpart : Bool → Finset (Fin n) := fun b => pOrbit p β (cRep b)
  let Spart : Bool → Finset (Fin n) := fun c => pOrbit p γ (sRep c)
  have hmem_Cpart : ∀ x : Fin n, x ∉ fixSet β ↔ (x ∈ Cpart false ∨ x ∈ Cpart true) := by
    intro x
    have : x ∉ fixSet β ↔ x ∈ (Finset.univ : Finset (Fin n)) \ fixSet β := by simp
    rw [this, ← hunionC, Finset.mem_union]
  have hmem_Spart : ∀ x : Fin n, x ∉ fixSet γ ↔ (x ∈ Spart false ∨ x ∈ Spart true) := by
    intro x
    have : x ∉ fixSet γ ↔ x ∈ (Finset.univ : Finset (Fin n)) \ fixSet γ := by simp
    rw [this, ← hunionS, Finset.mem_union]
  have hpart_invβ : ∀ (b : Bool) (t : ℕ) (j : Fin n),
      (β ^ t) j ∈ Cpart b ↔ j ∈ Cpart b := by
    intro b t j
    have hstep : ∀ u : ℕ, (β ^ u) j ∈ Cpart b → j ∈ Cpart b := by
      intro u hmem
      have : pOrbit p β ((β ^ u) j) = Cpart b := pOrbit_eq_of_mem hβ hmem
      rw [← this, pOrbit, Finset.mem_image]
      refine ⟨-((u : ZMod p)), Finset.mem_univ _, ?_⟩
      have hcast : β ^ u = β ^ (u : ZMod p).val := by
        rw [ZMod.val_natCast, pow_mod_eq_pow hβ]
      rw [hcast, ← Equiv.Perm.mul_apply, ← pow_add, ← pow_mod_eq_pow hβ, ← ZMod.val_add,
        neg_add_cancel, ZMod.val_zero, pow_zero, Equiv.Perm.one_apply]
    constructor
    · exact hstep t
    · intro hj
      have : pOrbit p β j = Cpart b := pOrbit_eq_of_mem hβ hj
      rw [← this, pOrbit, Finset.mem_image]
      refine ⟨(t : ZMod p), Finset.mem_univ _, ?_⟩
      rw [ZMod.val_natCast, pow_mod_eq_pow hβ]
  have hpart_invγ : ∀ (c : Bool) (t : ℕ) (s : Fin n),
      (γ ^ t) s ∈ Spart c ↔ s ∈ Spart c := by
    intro c t s
    have hstep : ∀ u : ℕ, (γ ^ u) s ∈ Spart c → s ∈ Spart c := by
      intro u hmem
      have : pOrbit p γ ((γ ^ u) s) = Spart c := pOrbit_eq_of_mem hγ hmem
      rw [← this, pOrbit, Finset.mem_image]
      refine ⟨-((u : ZMod p)), Finset.mem_univ _, ?_⟩
      have hcast : γ ^ u = γ ^ (u : ZMod p).val := by
        rw [ZMod.val_natCast, pow_mod_eq_pow hγ]
      rw [hcast, ← Equiv.Perm.mul_apply, ← pow_add, ← pow_mod_eq_pow hγ, ← ZMod.val_add,
        neg_add_cancel, ZMod.val_zero, pow_zero, Equiv.Perm.one_apply]
    constructor
    · exact hstep t
    · intro hs
      have : pOrbit p γ s = Spart c := pOrbit_eq_of_mem hγ hs
      rw [← this, pOrbit, Finset.mem_image]
      refine ⟨(t : ZMod p), Finset.mem_univ _, ?_⟩
      rw [ZMod.val_natCast, pow_mod_eq_pow hγ]
  let d : ℕ := 2 * p - f
  have hOddD : Odd d := by
    rcases hOddF with ⟨k, rfl⟩
    refine ⟨p - k - 1, ?_⟩
    omega
  have hd_eq : n - 2 * (fixSet α).card = d := by
    rw [hcard_fix]; omega
  let w : Bool → Bool → Bool → ℕ := fun a b c =>
    ((Cpart b).filter fun j => L (rRep a) j ∈ Spart c).card
  have hw_row_uniform : ∀ (a b c : Bool) {i : Fin n}, i ∈ Rpart a →
      ((Cpart b).filter fun j => L i j ∈ Spart c).card = w a b c := by
    intro a b c i hi
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hi
    symm
    refine Finset.card_bij (fun j _ => (β ^ t.val) j) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨(hpart_invβ b t.val j).mpr hj.1, ?_⟩
      rw [autotopism_pow hAuto t.val (rRep a) j]
      exact (hpart_invγ c t.val _).mpr hj.2
    · intro j₁ _ j₂ _ heq
      exact (β ^ t.val).injective heq
    · intro j hj
      rw [Finset.mem_filter] at hj
      refine ⟨(β ^ (-t).val) j, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨(hpart_invβ b (-t).val j).mpr hj.1, ?_⟩
        have hstep : (γ ^ t.val) (L (rRep a) ((β ^ (-t).val) j)) =
            L ((α ^ t.val) (rRep a)) j := by
          rw [← autotopism_pow hAuto t.val (rRep a) ((β ^ (-t).val) j)]
          have hβ_inv : (β ^ t.val) ((β ^ (-t).val) j) = j := by
            rw [← Equiv.Perm.mul_apply, ← pow_add, ← pow_mod_eq_pow hβ, ← ZMod.val_add,
              add_neg_cancel, ZMod.val_zero, pow_zero, Equiv.Perm.one_apply]
          rw [hβ_inv]
        rw [← hpart_invγ c t.val, hstep]
        exact hj.2
      · rw [← Equiv.Perm.mul_apply, ← pow_add, ← pow_mod_eq_pow hβ, ← ZMod.val_add,
          add_neg_cancel, ZMod.val_zero, pow_zero, Equiv.Perm.one_apply]
  have hcard_disj_split : ∀ {α' : Type} [DecidableEq α'] (A B : Finset α')
      (hdisj : Disjoint A B) (P Q : α' → Prop) [DecidablePred P] [DecidablePred Q]
      (hdisjPQ : ∀ x, ¬ (P x ∧ Q x)),
      ((A ∪ B).filter fun x => P x ∨ Q x).card =
        (A.filter P).card + (A.filter Q).card + ((B.filter P).card + (B.filter Q).card) := by
    intro α' _ A B hdisj P Q _ _ hdisjPQ
    rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
      Finset.filter_or, Finset.filter_or,
      Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun x _ hP hQ => hdisjPQ x ⟨hP, hQ⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun x _ hP hQ => hdisjPQ x ⟨hP, hQ⟩)]
  have hdisj_Spart_pred : ∀ s : Fin n, ¬ (s ∈ Spart false ∧ s ∈ Spart true) :=
    fun s ⟨h0, h1⟩ => Finset.disjoint_left.mp hdisjS h0 h1
  have hdisj_Cpart_pred : ∀ j : Fin n, ¬ (j ∈ Cpart false ∧ j ∈ Cpart true) :=
    fun j ⟨h0, h1⟩ => Finset.disjoint_left.mp hdisjC h0 h1
  -- 1. Row-plane sums equal `d`.
  have hRow_sum : ∀ a : Bool, (∑ b : Bool, ∑ c : Bool, w a b c) = d := by
    intro a
    simp only [Fintype.sum_bool]
    have hsplit := hcard_disj_split (Cpart false) (Cpart true) hdisjC
      (fun j => L (rRep a) j ∈ Spart false) (fun j => L (rRep a) j ∈ Spart true)
      (fun j => hdisj_Spart_pred (L (rRep a) j))
    have hfilt_eq : ((Cpart false ∪ Cpart true).filter fun j =>
        L (rRep a) j ∈ Spart false ∨ L (rRep a) j ∈ Spart true) =
        Finset.univ.filter fun j : Fin n => j ∉ fixSet β ∧ L (rRep a) j ∉ fixSet γ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hmem_Spart]
      change (j ∈ pOrbit p β (cRep false) ∪ pOrbit p β (cRep true) ∧ _) ↔ _
      rw [hunionC, Finset.mem_sdiff]
      simp
    rw [hfilt_eq, card_outside_cols_eq hL hSub (hrRep a), hd_eq] at hsplit
    dsimp [w]
    omega
  -- 2. Column-plane sums equal `d`.
  have hCol_sum : ∀ b : Bool, (∑ a : Bool, ∑ c : Bool, w a b c) = d := by
    intro b
    have hp_mul : p * (∑ a : Bool, ∑ c : Bool, w a b c) = p * d := by
      have hcell : ∀ a c : Bool,
          p * w a b c = ∑ j ∈ Cpart b, ((Rpart a).filter fun i => L i j ∈ Spart c).card := by
        intro a c
        have h1 : p * w a b c = ∑ i ∈ Rpart a, ((Cpart b).filter fun j => L i j ∈ Spart c).card := by
          have hcongr : (∑ i ∈ Rpart a, ((Cpart b).filter fun j => L i j ∈ Spart c).card) =
              ∑ _i ∈ Rpart a, w a b c :=
            Finset.sum_congr rfl fun i hi => hw_row_uniform a b c hi
          rw [hcongr, Finset.sum_const, smul_eq_mul, card_pOrbit hp hα (hrRep a)]
        rw [h1]
        simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        exact Finset.sum_comm
      simp only [Fintype.sum_bool, Nat.mul_add]
      rw [hcell true true, hcell true false, hcell false true, hcell false false,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      have hper_j : ∀ j ∈ Cpart b,
          ((Rpart true).filter (fun i => L i j ∈ Spart true)).card +
          ((Rpart true).filter (fun i => L i j ∈ Spart false)).card +
          (((Rpart false).filter (fun i => L i j ∈ Spart true)).card +
           ((Rpart false).filter (fun i => L i j ∈ Spart false)).card) = d := by
        intro j hj
        have hsplit := hcard_disj_split (Rpart false) (Rpart true) hdisjR
          (fun i => L i j ∈ Spart false) (fun i => L i j ∈ Spart true)
          (fun i => hdisj_Spart_pred (L i j))
        have hfilt_eq : ((Rpart false ∪ Rpart true).filter fun i =>
            L i j ∈ Spart false ∨ L i j ∈ Spart true) =
            Finset.univ.filter fun i : Fin n => i ∉ fixSet α ∧ L i j ∉ fixSet γ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hmem_Spart]
          change (i ∈ pOrbit p α (rRep false) ∪ pOrbit p α (rRep true) ∧ _) ↔ _
          rw [hunionR, Finset.mem_sdiff]
          simp
        have hj_not_fix : j ∉ fixSet β := by
          have : j ∈ (Finset.univ : Finset (Fin n)) \ fixSet β :=
            pOrbit_subset_sdiff_fixSet hβ (hcRep b) hj
          exact (Finset.mem_sdiff.mp this).2
        rw [hfilt_eq, card_outside_rows_eq hL hSub hj_not_fix, hd_eq] at hsplit
        omega
      rw [Finset.sum_congr rfl hper_j, Finset.sum_const, smul_eq_mul, card_pOrbit hp hβ (hcRep b)]
    exact Nat.eq_of_mul_eq_mul_left hp.pos hp_mul
  -- 3. Symbol-plane sums equal `d`.
  have hSym_sum : ∀ c : Bool, (∑ a : Bool, ∑ b : Bool, w a b c) = d := by
    intro c
    have hp_mul : p * (∑ a : Bool, ∑ b : Bool, w a b c) = p * d := by
      have hcell : ∀ a b : Bool,
          p * w a b c =
            ∑ s ∈ Spart c, ((Rpart a).filter fun i => ∃ j ∈ Cpart b, L i j = s).card := by
        intro a b
        have h1 : p * w a b c = ∑ i ∈ Rpart a, ((Cpart b).filter fun j => L i j ∈ Spart c).card := by
          have hcongr : (∑ i ∈ Rpart a, ((Cpart b).filter fun j => L i j ∈ Spart c).card) =
              ∑ _i ∈ Rpart a, w a b c :=
            Finset.sum_congr rfl fun i hi => hw_row_uniform a b c hi
          rw [hcongr, Finset.sum_const, smul_eq_mul, card_pOrbit hp hα (hrRep a)]
        rw [h1]
        have hper_i : ∀ i ∈ Rpart a,
            ((Cpart b).filter fun j => L i j ∈ Spart c).card =
              ∑ s ∈ Spart c, if ∃ j ∈ Cpart b, L i j = s then 1 else 0 := by
          intro i _
          rw [← Finset.card_filter]
          refine Finset.card_bij (fun j _ => L i j) ?_ ?_ ?_
          · intro j hj
            rw [Finset.mem_filter] at hj ⊢
            exact ⟨hj.2, j, hj.1, rfl⟩
          · intro j₁ _ j₂ _ heq
            exact (hL.1 i).1 heq
          · intro s hs
            rw [Finset.mem_filter] at hs
            obtain ⟨j, hj, rfl⟩ := hs.2
            exact ⟨j, Finset.mem_filter.mpr ⟨hj, hs.1⟩, rfl⟩
        rw [Finset.sum_congr rfl hper_i, Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      simp only [Fintype.sum_bool, Nat.mul_add]
      rw [hcell true true, hcell true false, hcell false true, hcell false false,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      have hper_s : ∀ s ∈ Spart c,
          ((Rpart true).filter (fun i => ∃ j ∈ Cpart true, L i j = s)).card +
          ((Rpart true).filter (fun i => ∃ j ∈ Cpart false, L i j = s)).card +
          (((Rpart false).filter (fun i => ∃ j ∈ Cpart true, L i j = s)).card +
           ((Rpart false).filter (fun i => ∃ j ∈ Cpart false, L i j = s)).card) = d := by
        intro s hs
        have hdisj_ex : ∀ i : Fin n,
            ¬ ((∃ j ∈ Cpart false, L i j = s) ∧ (∃ j ∈ Cpart true, L i j = s)) := by
          rintro i ⟨⟨j₀, hj₀, h0⟩, ⟨j₁, hj₁, h1⟩⟩
          have hjeq : j₀ = j₁ := (hL.1 i).1 (h0.trans h1.symm)
          subst hjeq
          exact hdisj_Cpart_pred j₀ ⟨hj₀, hj₁⟩
        have hsplit := hcard_disj_split (Rpart false) (Rpart true) hdisjR
          (fun i => ∃ j ∈ Cpart false, L i j = s) (fun i => ∃ j ∈ Cpart true, L i j = s) hdisj_ex
        have hfilt_eq : ((Rpart false ∪ Rpart true).filter fun i =>
            (∃ j ∈ Cpart false, L i j = s) ∨ (∃ j ∈ Cpart true, L i j = s)) =
            Finset.univ.filter fun i : Fin n => i ∉ fixSet α ∧ ∃ j : Fin n, j ∉ fixSet β ∧ L i j = s := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine and_congr ?_ ?_
          · change (i ∈ pOrbit p α (rRep false) ∪ pOrbit p α (rRep true)) ↔ _
            rw [hunionR, Finset.mem_sdiff]
            simp
          · constructor
            · rintro (⟨j, hj, hLij⟩ | ⟨j, hj, hLij⟩)
              · exact ⟨j, (hmem_Cpart j).mpr (Or.inl hj), hLij⟩
              · exact ⟨j, (hmem_Cpart j).mpr (Or.inr hj), hLij⟩
            · rintro ⟨j, hj, hLij⟩
              rcases (hmem_Cpart j).mp hj with hj0 | hj1
              · exact Or.inl ⟨j, hj0, hLij⟩
              · exact Or.inr ⟨j, hj1, hLij⟩
        have hs_not_fix : s ∉ fixSet γ := by
          have : s ∈ (Finset.univ : Finset (Fin n)) \ fixSet γ :=
            pOrbit_subset_sdiff_fixSet hγ (hsRep c) hs
          exact (Finset.mem_sdiff.mp this).2
        rw [hfilt_eq, card_outside_rows_of_outside_symbol_eq hL hSub hs_not_fix, hd_eq] at hsplit
        omega
      rw [Finset.sum_congr rfl hper_s, Finset.sum_const, smul_eq_mul, card_pOrbit hp hγ (hsRep c)]
    exact Nat.eq_of_mul_eq_mul_left hp.pos hp_mul
  obtain ⟨a₀, b₀, c₀, hpos0, hpos1⟩ :=
    two_by_two_by_two_odd_regular_complementary_pair w d hOddD hRow_sum hCol_sum hSym_sum
  obtain ⟨j₀, hj₀_filt⟩ := Finset.card_pos.mp hpos0
  obtain ⟨j₁, hj₁_filt⟩ := Finset.card_pos.mp hpos1
  have hj₀_C : j₀ ∈ Cpart b₀ := (Finset.mem_filter.mp hj₀_filt).1
  have hs₀_S : L (rRep a₀) j₀ ∈ Spart c₀ := (Finset.mem_filter.mp hj₀_filt).2
  have hj₁_C : j₁ ∈ Cpart (!b₀) := (Finset.mem_filter.mp hj₁_filt).1
  have hs₁_S : L (rRep (!a₀)) j₁ ∈ Spart (!c₀) := (Finset.mem_filter.mp hj₁_filt).2
  have hex_t : ∀ (a : Bool) (i : Fin n), i ∈ Rpart a → ∃ t : ZMod p, (α ^ t.val) (rRep a) = i := by
    intro a i hi
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hi
    exact ⟨t, ht⟩
  have hpart_split_R : Rpart a₀ ∪ Rpart (!a₀) = (Finset.univ : Finset (Fin n)) \ fixSet α := by
    cases a₀ <;> simp [Rpart, hunionR, Finset.union_comm]
  have hpart_split_C : Cpart b₀ ∪ Cpart (!b₀) = (Finset.univ : Finset (Fin n)) \ fixSet β := by
    cases b₀ <;> simp [Cpart, hunionC, Finset.union_comm]
  have hpart_split_S : Spart c₀ ∪ Spart (!c₀) = (Finset.univ : Finset (Fin n)) \ fixSet γ := by
    cases c₀ <;> simp [Spart, hunionS, Finset.union_comm]
  have hdisj_a₀ : Disjoint (Rpart a₀) (Rpart (!a₀)) := by
    cases a₀
    · exact hdisjR
    · exact hdisjR.symm
  have hdisj_b₀ : Disjoint (Cpart b₀) (Cpart (!b₀)) := by
    cases b₀
    · exact hdisjC
    · exact hdisjC.symm
  have hdisj_c₀ : Disjoint (Spart c₀) (Spart (!c₀)) := by
    cases c₀
    · exact hdisjS
    · exact hdisjS.symm
  let c_out : Fin n → Fin n := fun i =>
    if h0 : i ∈ Rpart a₀ then
      (β ^ (Classical.choose (hex_t a₀ i h0)).val) j₀
    else if h1 : i ∈ Rpart (!a₀) then
      (β ^ (Classical.choose (hex_t (!a₀) i h1)).val) j₁
    else j₀
  have hc_out_0 : ∀ {i : Fin n} (h0 : i ∈ Rpart a₀),
      c_out i ∈ Cpart b₀ ∧ L i (c_out i) ∈ Spart c₀ ∧
      (α ^ (Classical.choose (hex_t a₀ i h0)).val) (rRep a₀) = i ∧
      c_out i = (β ^ (Classical.choose (hex_t a₀ i h0)).val) j₀ ∧
      L i (c_out i) =
        (γ ^ (Classical.choose (hex_t a₀ i h0)).val) (L (rRep a₀) j₀) := by
    intro i h0
    let t := Classical.choose (hex_t a₀ i h0)
    have ht : (α ^ t.val) (rRep a₀) = i := Classical.choose_spec (hex_t a₀ i h0)
    have hc_eq : c_out i = (β ^ t.val) j₀ := by simp only [c_out, h0, ↓reduceDIte]; rfl
    have hc_mem : (β ^ t.val) j₀ ∈ Cpart b₀ := (hpart_invβ b₀ t.val j₀).mpr hj₀_C
    have hL_eq : L i (c_out i) = (γ ^ t.val) (L (rRep a₀) j₀) := by
      have hrow : L i ((β ^ t.val) j₀) = L ((α ^ t.val) (rRep a₀)) ((β ^ t.val) j₀) :=
        congrFun (congrArg L ht.symm) _
      rw [hc_eq, hrow, autotopism_pow hAuto t.val (rRep a₀) j₀]
    have hs_mem : L i (c_out i) ∈ Spart c₀ := by
      rw [hL_eq]
      exact (hpart_invγ c₀ t.val _).mpr hs₀_S
    exact ⟨hc_eq ▸ hc_mem, hs_mem, ht, hc_eq, hL_eq⟩
  have hc_out_1 : ∀ {i : Fin n} (h1 : i ∈ Rpart (!a₀)),
      c_out i ∈ Cpart (!b₀) ∧ L i (c_out i) ∈ Spart (!c₀) ∧
      (α ^ (Classical.choose (hex_t (!a₀) i h1)).val) (rRep (!a₀)) = i ∧
      c_out i = (β ^ (Classical.choose (hex_t (!a₀) i h1)).val) j₁ ∧
      L i (c_out i) =
        (γ ^ (Classical.choose (hex_t (!a₀) i h1)).val) (L (rRep (!a₀)) j₁) := by
    intro i h1
    have hnot0 : i ∉ Rpart a₀ := Finset.disjoint_right.mp hdisj_a₀ h1
    let t := Classical.choose (hex_t (!a₀) i h1)
    have ht : (α ^ t.val) (rRep (!a₀)) = i := Classical.choose_spec (hex_t (!a₀) i h1)
    have hc_eq : c_out i = (β ^ t.val) j₁ := by simp only [c_out, hnot0, h1, ↓reduceDIte]; rfl
    have hc_mem : (β ^ t.val) j₁ ∈ Cpart (!b₀) := (hpart_invβ (!b₀) t.val j₁).mpr hj₁_C
    have hL_eq : L i (c_out i) = (γ ^ t.val) (L (rRep (!a₀)) j₁) := by
      have hrow : L i ((β ^ t.val) j₁) = L ((α ^ t.val) (rRep (!a₀))) ((β ^ t.val) j₁) :=
        congrFun (congrArg L ht.symm) _
      rw [hc_eq, hrow, autotopism_pow hAuto t.val (rRep (!a₀)) j₁]
    have hs_mem : L i (c_out i) ∈ Spart (!c₀) := by
      rw [hL_eq]
      exact (hpart_invγ (!c₀) t.val _).mpr hs₁_S
    exact ⟨hc_eq ▸ hc_mem, hs_mem, ht, hc_eq, hL_eq⟩
  have hj₀_not_fix : j₀ ∉ fixSet β :=
    (Finset.mem_sdiff.mp (pOrbit_subset_sdiff_fixSet hβ (hcRep b₀) hj₀_C)).2
  have hj₁_not_fix : j₁ ∉ fixSet β :=
    (Finset.mem_sdiff.mp (pOrbit_subset_sdiff_fixSet hβ (hcRep (!b₀)) hj₁_C)).2
  have hs₀_not_fix : L (rRep a₀) j₀ ∉ fixSet γ :=
    (Finset.mem_sdiff.mp (pOrbit_subset_sdiff_fixSet hγ (hsRep c₀) hs₀_S)).2
  have hs₁_not_fix : L (rRep (!a₀)) j₁ ∉ fixSet γ :=
    (Finset.mem_sdiff.mp (pOrbit_subset_sdiff_fixSet hγ (hsRep (!c₀)) hs₁_S)).2
  refine hasTransversal_of_subsquare_and_outside_bij hSubT c_out ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩
  · intro i hi
    have hi_un : i ∈ Rpart a₀ ∪ Rpart (!a₀) := hpart_split_R.symm ▸ hi
    rw [Finset.mem_coe, ← hpart_split_C, Finset.mem_union]
    rcases Finset.mem_union.mp hi_un with h0 | h1
    · exact Or.inl (hc_out_0 h0).1
    · exact Or.inr (hc_out_1 h1).1
  · intro iₐ hia i_b hib heq
    have hia_un : iₐ ∈ Rpart a₀ ∪ Rpart (!a₀) := hpart_split_R.symm ▸ hia
    have hib_un : i_b ∈ Rpart a₀ ∪ Rpart (!a₀) := hpart_split_R.symm ▸ hib
    rcases Finset.mem_union.mp hia_un with ha0 | ha1 <;>
      rcases Finset.mem_union.mp hib_un with hb0 | hb1
    · obtain ⟨_, _, hta, hca, _⟩ := hc_out_0 ha0
      obtain ⟨_, _, htb, hcb, _⟩ := hc_out_0 hb0
      rw [hca, hcb] at heq
      have hteq := pOrbit_map_inj hp hβ hj₀_not_fix heq
      rw [← hta, ← htb, hteq]
    · exfalso
      exact Finset.disjoint_left.mp hdisj_b₀ (hc_out_0 ha0).1 (heq ▸ (hc_out_1 hb1).1)
    · exfalso
      exact Finset.disjoint_left.mp hdisj_b₀ (heq ▸ (hc_out_0 hb0).1) (hc_out_1 ha1).1
    · obtain ⟨_, _, hta, hca, _⟩ := hc_out_1 ha1
      obtain ⟨_, _, htb, hcb, _⟩ := hc_out_1 hb1
      rw [hca, hcb] at heq
      have hteq := pOrbit_map_inj hp hβ hj₁_not_fix heq
      rw [← hta, ← htb, hteq]
  · intro j hj
    have hj_un : j ∈ Cpart b₀ ∪ Cpart (!b₀) := hpart_split_C.symm ▸ hj
    rcases Finset.mem_union.mp hj_un with hj0 | hj1
    · have horb0 : pOrbit p β j₀ = Cpart b₀ := pOrbit_eq_of_mem hβ hj₀_C
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (horb0.symm ▸ hj0)
      have hi0 : (α ^ t.val) (rRep a₀) ∈ Rpart a₀ :=
        Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩
      have hi_mem : (α ^ t.val) (rRep a₀) ∈ (Finset.univ : Finset (Fin n)) \ fixSet α :=
        hpart_split_R ▸ Finset.mem_union_left _ hi0
      refine ⟨(α ^ t.val) (rRep a₀), hi_mem, ?_⟩
      obtain ⟨_, _, hti, hci, _⟩ := hc_out_0 hi0
      have hteq := pOrbit_map_inj hp hα (hrRep a₀) hti
      rw [hci, hteq]
    · have horb1 : pOrbit p β j₁ = Cpart (!b₀) := pOrbit_eq_of_mem hβ hj₁_C
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (horb1.symm ▸ hj1)
      have hi1 : (α ^ t.val) (rRep (!a₀)) ∈ Rpart (!a₀) :=
        Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩
      have hi_mem : (α ^ t.val) (rRep (!a₀)) ∈ (Finset.univ : Finset (Fin n)) \ fixSet α :=
        hpart_split_R ▸ Finset.mem_union_right _ hi1
      refine ⟨(α ^ t.val) (rRep (!a₀)), hi_mem, ?_⟩
      obtain ⟨_, _, hti, hci, _⟩ := hc_out_1 hi1
      have hteq := pOrbit_map_inj hp hα (hrRep (!a₀)) hti
      rw [hci, hteq]
  · intro i hi
    have hi_un : i ∈ Rpart a₀ ∪ Rpart (!a₀) := hpart_split_R.symm ▸ hi
    rw [Finset.mem_coe, ← hpart_split_S, Finset.mem_union]
    rcases Finset.mem_union.mp hi_un with h0 | h1
    · exact Or.inl (hc_out_0 h0).2.1
    · exact Or.inr (hc_out_1 h1).2.1
  · intro iₐ hia i_b hib heq
    dsimp at heq
    have hia_un : iₐ ∈ Rpart a₀ ∪ Rpart (!a₀) := hpart_split_R.symm ▸ hia
    have hib_un : i_b ∈ Rpart a₀ ∪ Rpart (!a₀) := hpart_split_R.symm ▸ hib
    rcases Finset.mem_union.mp hia_un with ha0 | ha1 <;>
      rcases Finset.mem_union.mp hib_un with hb0 | hb1
    · obtain ⟨_, _, hta, _, hLa⟩ := hc_out_0 ha0
      obtain ⟨_, _, htb, _, hLb⟩ := hc_out_0 hb0
      rw [hLa, hLb] at heq
      have hteq := pOrbit_map_inj hp hγ hs₀_not_fix heq
      rw [← hta, ← htb, hteq]
    · exfalso
      exact Finset.disjoint_left.mp hdisj_c₀ (hc_out_0 ha0).2.1 (heq ▸ (hc_out_1 hb1).2.1)
    · exfalso
      exact Finset.disjoint_left.mp hdisj_c₀ (heq ▸ (hc_out_0 hb0).2.1) (hc_out_1 ha1).2.1
    · obtain ⟨_, _, hta, _, hLa⟩ := hc_out_1 ha1
      obtain ⟨_, _, htb, _, hLb⟩ := hc_out_1 hb1
      rw [hLa, hLb] at heq
      have hteq := pOrbit_map_inj hp hγ hs₁_not_fix heq
      rw [← hta, ← htb, hteq]
  · intro s hs
    have hs_un : s ∈ Spart c₀ ∪ Spart (!c₀) := hpart_split_S.symm ▸ hs
    rcases Finset.mem_union.mp hs_un with hs0 | hs1
    · have horb0 : pOrbit p γ (L (rRep a₀) j₀) = Spart c₀ := pOrbit_eq_of_mem hγ hs₀_S
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (horb0.symm ▸ hs0)
      have hi0 : (α ^ t.val) (rRep a₀) ∈ Rpart a₀ :=
        Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩
      have hi_mem : (α ^ t.val) (rRep a₀) ∈ (Finset.univ : Finset (Fin n)) \ fixSet α :=
        hpart_split_R ▸ Finset.mem_union_left _ hi0
      refine ⟨(α ^ t.val) (rRep a₀), hi_mem, ?_⟩
      dsimp
      obtain ⟨_, _, hti, _, hLi⟩ := hc_out_0 hi0
      have hteq := pOrbit_map_inj hp hα (hrRep a₀) hti
      rw [hLi, hteq]
    · have horb1 : pOrbit p γ (L (rRep (!a₀)) j₁) = Spart (!c₀) := pOrbit_eq_of_mem hγ hs₁_S
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (horb1.symm ▸ hs1)
      have hi1 : (α ^ t.val) (rRep (!a₀)) ∈ Rpart (!a₀) :=
        Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩
      have hi_mem : (α ^ t.val) (rRep (!a₀)) ∈ (Finset.univ : Finset (Fin n)) \ fixSet α :=
        hpart_split_R ▸ Finset.mem_union_right _ hi1
      refine ⟨(α ^ t.val) (rRep (!a₀)), hi_mem, ?_⟩
      dsimp
      obtain ⟨_, _, hti, _, hLi⟩ := hc_out_1 hi1
      have hteq := pOrbit_map_inj hp hα (hrRep (!a₀)) hti
      rw [hLi, hteq]

end TruthMines.RyserLatinSquareTransversal
