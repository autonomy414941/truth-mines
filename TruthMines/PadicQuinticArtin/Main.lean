import TruthMines.PadicQuinticArtin.PadicMinimization
import TruthMines.PadicQuinticArtin.SubspaceExtraction

/-!
# Artin's Conjecture for Quintic Forms in `N ≥ 26` Variables over `ℚ₇`

This module completes the machine-checked reduction of Emil Artin's conjecture for homogeneous
quintic forms (`d = 5`) in `N ≥ 26 = 5² + 1` variables over the `7`-adic field `ℚ₇` to the exact
finite-field obstruction verified by `certificates/quintic-artin-p7`:

1. **Coordinate-hyperplane restriction (`dropCoord`)**: restricting any 5-variable nonsingular-zero-free
   tournament quintic `G : MvPolynomial (Fin 5) (ZMod 7)` to each of its five 4-variable coordinate
   hyperplanes `x_r = 0` (`r : Fin 5`) yields five 4-variable tournament quintics
   `dropCoord r G : MvPolynomial (Fin 4) (ZMod 7)`.
2. **Vertex degree cap and binary edge dichotomy (Dumke Lemma 5)**: every monomial in the support
   of any `IsTournamentQuintic K g` has degree `≤ 3` in every variable (all `x_i⁵` and `x_i⁴ x_j`
   coefficients vanish), and for every `i ≠ j` among the two binary edge monomials `x_i³ x_j²` and
   `x_i² x_j³` **exactly one** has non-zero coefficient in `g`.
3. **4-vertex tournament canonicalization (`four_vertex_tournament_shapes`)**: every 4-vertex
   tournament is isomorphic under `S₄` (`Equiv.Perm (Fin 4)`) to one of the four canonical
   tournament shapes `g₁, g₂, g₃, g₄` (`CanonicalShape`), checked in the Lean 4 kernel via `decide`.
   Consequently, every `IsTournamentQuintic 4 g` maps under some `σ : Equiv.Perm (Fin 4)` to
   `HasCanonicalTournamentShape s (rename σ g)` for some `s : Fin 4` — matching the exact search
   space verified exhaustively in `certificates/quintic-artin-p7/verify.cpp`.
4. **Main theorem (`padic_quintic_artin_seven_of_certificate`)**: given the finite-field certificate
   `QuinaryCanonicalFaceObstruction7`, every homogeneous quintic form
   `F : MvPolynomial (Fin N) ℚ_[7]` in `N ≥ 26` variables admits a nontrivial `ℚ₇`-rational zero,
   establishing `7 ∉ Y₅` for the Ax–Kochen degree-5 exceptional prime set `Y₅ ⊆ {2, 3, 5, 7}`.
-/

set_option autoImplicit false

namespace TruthMines.PadicQuinticArtin

open Finset MvPolynomial

section TournamentMonomialStructure

/-- Evaluating a homogeneous degree-`d` polynomial at the `k`-th standard basis vector `e_k`
extracts the coefficient of `x_k^d`. -/
lemma eval_single_eq_coeff_single {K d : ℕ} {P : MvPolynomial (Fin K) (ZMod 7)}
    (hP : P.IsHomogeneous d) (k : Fin K) :
    eval (Pi.single k (1 : ZMod 7)) P = P.coeff (Finsupp.single k d) := by
  classical
  rw [eval_eq']
  have hterm : ∀ m ∈ P.support,
      P.coeff m * (∏ i : Fin K, ((Pi.single k (1 : ZMod 7) : Fin K → ZMod 7) i) ^ m i) =
        if m = Finsupp.single k d then P.coeff (Finsupp.single k d) else 0 := by
    intro m hm
    have hdeg : (∑ i : Fin K, m i) = d :=
      (finsupp_weight_one_eq_sum m).symm.trans (hP (mem_support_iff.mp hm))
    by_cases hmeq : m = Finsupp.single k d
    · subst hmeq
      simp only [ite_true]
      have hprod :
          (∏ i : Fin K, ((Pi.single k (1 : ZMod 7) : Fin K → ZMod 7) i) ^ (Finsupp.single k d i)) =
            1 := by
        refine Finset.prod_eq_one fun i _ => ?_
        by_cases hik : i = k
        · subst hik; simp
        · have hki : k ≠ i := Ne.symm hik
          simp [hik]
      rw [hprod, mul_one]
    · simp only [hmeq, ite_false]
      have hex : ∃ i₀ : Fin K, i₀ ≠ k ∧ m i₀ ≠ 0 := by
        by_contra hno
        have hall : ∀ i : Fin K, i ≠ k → m i = 0 := fun i hik =>
          by_contra fun hmi => hno ⟨i, hik, hmi⟩
        apply hmeq
        have hmk : m k = d := by
          rw [← hdeg, Finset.sum_eq_single k]
          · intro i _ hik; exact hall i hik
          · intro hk; exact (hk (Finset.mem_univ k)).elim
        ext i
        by_cases hik : i = k
        · subst hik; simp [hmk]
        · have hki : k ≠ i := Ne.symm hik
          simp [hall i hik, hki]
      rcases hex with ⟨i₀, hi₀k, hmi₀⟩
      have hprod0 : (∏ i : Fin K, ((Pi.single k (1 : ZMod 7) : Fin K → ZMod 7) i) ^ m i) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        rw [Pi.single_eq_of_ne hi₀k, zero_pow hmi₀]
      rw [hprod0, mul_zero]
  rw [Finset.sum_congr rfl hterm]
  by_cases hmem : Finsupp.single k d ∈ P.support
  · rw [Finset.sum_ite_eq' P.support (Finsupp.single k d),
      ite_eq_left_iff.mpr fun h => (h hmem).elim]
  · rw [Finset.sum_ite_eq' P.support (Finsupp.single k d),
      ite_eq_right_iff.mpr fun h => (hmem h).elim]
    exact (notMem_support_iff.mp hmem).symm

/-- Every monomial in the support of a `K`-variable tournament quintic `g` has degree at most `3`
in every coordinate (`x_k⁵` and `x_k⁴ x_j` all vanish). -/
theorem tournamentQuintic_deg_le_three {K : ℕ} {g : MvPolynomial (Fin K) (ZMod 7)}
    (hg : IsTournamentQuintic K g) {m : Fin K →₀ ℕ} (hm : m ∈ g.support) (k : Fin K) :
    m k ≤ 3 := by
  classical
  rcases hg with ⟨hg_hom, hg_sing, hg_vert, _⟩
  have hdeg : (∑ i : Fin K, m i) = 5 :=
    (finsupp_weight_one_eq_sum m).symm.trans (hg_hom (mem_support_iff.mp hm))
  by_contra hgt
  have hge4 : 4 ≤ m k := by omega
  have hsplit : m k + ∑ i ∈ Finset.univ.erase k, m i = 5 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ k), hdeg]
  have hrest_le : (∑ i ∈ Finset.univ.erase k, m i) ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hrest_le with hrest0 | hrest1
  · have hall0 : ∀ i ∈ Finset.univ.erase k, m i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Nat.zero_le _).mp hrest0
    have hmk5 : m k = 5 := by omega
    have hm_eq : m = Finsupp.single k 5 := by
      ext i
      by_cases hik : i = k
      · subst hik; simp [hmk5]
      · have hki : k ≠ i := Ne.symm hik
        simp [hall0 i (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩), hki]
    have hc0 : g.coeff (Finsupp.single k 5) = 0 := by
      rw [← eval_single_eq_coeff_single hg_hom k]
      exact hg_vert k
    exact (mem_support_iff.mp hm) (hm_eq ▸ hc0)
  · have hmk4 : m k = 4 := by omega
    have hex_j : ∃ j ∈ Finset.univ.erase k, m j ≠ 0 := by
      by_contra hno
      have hall : ∀ j ∈ Finset.univ.erase k, m j = 0 := fun j hj =>
        by_contra fun hmj => hno ⟨j, hj, hmj⟩
      have : (∑ i ∈ Finset.univ.erase k, m i) = 0 := Finset.sum_eq_zero hall
      omega
    rcases hex_j with ⟨j, hj_er, hmj_ne⟩
    have hjk : j ≠ k := (Finset.mem_erase.mp hj_er).1
    have hkj : k ≠ j := Ne.symm hjk
    have hmj_le : m j ≤ ∑ i ∈ Finset.univ.erase k, m i :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj_er
    have hmj1 : m j = 1 := by omega
    have hm_eq : m = Finsupp.single k 4 + Finsupp.single j 1 := by
      have hrest_er : (∑ i ∈ (Finset.univ.erase k).erase j, m i) = 0 := by
        have h2 := Finset.add_sum_erase (Finset.univ.erase k) m hj_er
        omega
      have hall0 : ∀ i ∈ (Finset.univ.erase k).erase j, m i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Nat.zero_le _).mp hrest_er
      ext i
      by_cases hik : i = k
      · subst hik; simp [hmk4, hjk]
      · by_cases hij : i = j
        · subst hij; simp [hmj1, hkj]
        · have hi_mem : i ∈ (Finset.univ.erase k).erase j :=
            Finset.mem_erase.mpr ⟨hij, Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩⟩
          have hki : k ≠ i := Ne.symm hik
          have hji : j ≠ i := Ne.symm hij
          simp [hall0 i hi_mem, hki, hji]
    have hder_hom : (pderiv j g).IsHomogeneous 4 := isHomogeneous_pderiv hg_hom j
    have hder_ev : eval (Pi.single k 1) (pderiv j g) = 0 := hg_sing _ (hg_vert k) j
    have hkj0 : (Finsupp.single k 4 : Fin K →₀ ℕ) j = 0 := by
      simp [hkj]
    rw [eval_single_eq_coeff_single hder_hom k, coeff_pderiv, hkj0] at hder_ev
    norm_num at hder_ev
    exact (mem_support_iff.mp hm) (hm_eq ▸ hder_ev)

private lemma eval_binary_combination_quintic {K : ℕ} {g : MvPolynomial (Fin K) (ZMod 7)}
    (hg : IsTournamentQuintic K g) {i j : Fin K} (hij : i ≠ j) (a b : ZMod 7) :
    eval (a • (Pi.single i (1 : ZMod 7) : Fin K → ZMod 7) +
      b • (Pi.single j (1 : ZMod 7) : Fin K → ZMod 7)) g =
      g.coeff (Finsupp.single i 3 + Finsupp.single j 2) * (a ^ 3 * b ^ 2) +
        g.coeff (Finsupp.single i 2 + Finsupp.single j 3) * (a ^ 2 * b ^ 3) := by
  classical
  let m₃₂ : Fin K →₀ ℕ := Finsupp.single i 3 + Finsupp.single j 2
  let m₂₃ : Fin K →₀ ℕ := Finsupp.single i 2 + Finsupp.single j 3
  have hji : j ≠ i := Ne.symm hij
  have hm_ne : m₃₂ ≠ m₂₃ := by
    intro h
    have hi32 : m₃₂ i = m₂₃ i := congr_arg (· i) h
    simp [m₃₂, m₂₃, hji] at hi32
  let v : Fin K → ZMod 7 :=
    a • (Pi.single i (1 : ZMod 7) : Fin K → ZMod 7) +
      b • (Pi.single j (1 : ZMod 7) : Fin K → ZMod 7)
  have hv_i : v i = a := by simp [v, hij]
  have hv_j : v j = b := by simp [v, hji]
  have hv_other : ∀ l : Fin K, l ≠ i → l ≠ j → v l = 0 := by
    intro l hli hlj
    simp [v, Pi.single_eq_of_ne hli, Pi.single_eq_of_ne hlj]
  have hprod_m₃₂ : (∏ l : Fin K, v l ^ m₃₂ l) = a ^ 3 * b ^ 2 := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    have hrest : (∏ l ∈ (Finset.univ.erase i).erase j, v l ^ m₃₂ l) = 1 := by
      refine Finset.prod_eq_one fun l hl => ?_
      have hlj : j ≠ l := Ne.symm (Finset.mem_erase.mp hl).1
      have hli : i ≠ l := Ne.symm (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
      simp [m₃₂, hli, hlj]
    rw [hrest, mul_one]
    simp [m₃₂, hv_i, hv_j, hij, hji]
  have hprod_m₂₃ : (∏ l : Fin K, v l ^ m₂₃ l) = a ^ 2 * b ^ 3 := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    have hrest : (∏ l ∈ (Finset.univ.erase i).erase j, v l ^ m₂₃ l) = 1 := by
      refine Finset.prod_eq_one fun l hl => ?_
      have hlj : j ≠ l := Ne.symm (Finset.mem_erase.mp hl).1
      have hli : i ≠ l := Ne.symm (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
      simp [m₂₃, hli, hlj]
    rw [hrest, mul_one]
    simp [m₂₃, hv_i, hv_j, hij, hji]
  change eval v g = g.coeff m₃₂ * (a ^ 3 * b ^ 2) + g.coeff m₂₃ * (a ^ 2 * b ^ 3)
  rw [eval_eq']
  have hsub : ∀ m ∈ g.support, m ∉ ({m₃₂, m₂₃} : Finset (Fin K →₀ ℕ)) →
      g.coeff m * (∏ l : Fin K, v l ^ m l) = 0 := by
    intro m hm hnot
    have hex_l : ∃ l : Fin K, l ≠ i ∧ l ≠ j ∧ m l ≠ 0 := by
      by_contra hno'
      have hno : ∀ l : Fin K, l ≠ i → l ≠ j → m l = 0 := fun l h1 h2 =>
        by_contra fun h3 => hno' ⟨l, h1, h2, h3⟩
      have hdeg : (∑ l : Fin K, m l) = 5 :=
        (finsupp_weight_one_eq_sum m).symm.trans (hg.1 (mem_support_iff.mp hm))
      have hsum_ij : m i + m j = 5 := by
        rw [← hdeg, ← Finset.add_sum_erase Finset.univ m (Finset.mem_univ i),
          ← Finset.add_sum_erase (Finset.univ.erase i) m
            (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
        have h0 : (∑ l ∈ (Finset.univ.erase i).erase j, m l) = 0 := by
          refine Finset.sum_eq_zero fun l hl => ?_
          exact hno l (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1 (Finset.mem_erase.mp hl).1
        rw [h0, add_zero]
      have hmi_le : m i ≤ 3 := tournamentQuintic_deg_le_three hg hm i
      have hmj_le : m j ≤ 3 := tournamentQuintic_deg_le_three hg hm j
      have hcases : (m i = 3 ∧ m j = 2) ∨ (m i = 2 ∧ m j = 3) := by omega
      apply hnot
      rcases hcases with ⟨hi3, hj2⟩ | ⟨hi2, hj3⟩
      · refine Finset.mem_insert.mpr (Or.inl ?_)
        ext l
        by_cases hli : l = i
        · subst hli; simp [m₃₂, hi3, hji]
        · by_cases hlj : l = j
          · subst hlj; simp [m₃₂, hj2, hij]
          · simp [m₃₂, hno l hli hlj, Ne.symm hli, Ne.symm hlj]
      · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr ?_))
        ext l
        by_cases hli : l = i
        · subst hli; simp [m₂₃, hi2, hji]
        · by_cases hlj : l = j
          · subst hlj; simp [m₂₃, hj3, hij]
          · simp [m₂₃, hno l hli hlj, Ne.symm hli, Ne.symm hlj]
    rcases hex_l with ⟨l, hli, hlj, hml⟩
    have hprod0 : (∏ r : Fin K, v r ^ m r) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ l) ?_
      rw [hv_other l hli hlj, zero_pow hml]
    rw [hprod0, mul_zero]
  have hsum_eq :
      (∑ m ∈ g.support, g.coeff m * ∏ l : Fin K, v l ^ m l) =
        ∑ m ∈ ({m₃₂, m₂₃} : Finset (Fin K →₀ ℕ)), g.coeff m * ∏ l : Fin K, v l ^ m l := by
    let S := g.support
    let T : Finset (Fin K →₀ ℕ) := {m₃₂, m₂₃}
    have h1 := Finset.sum_sdiff (s₁ := S ∩ T) (s₂ := S) Finset.inter_subset_left
      (f := fun m => g.coeff m * ∏ l : Fin K, v l ^ m l)
    have h2 := Finset.sum_sdiff (s₁ := S ∩ T) (s₂ := T) Finset.inter_subset_right
      (f := fun m => g.coeff m * ∏ l : Fin K, v l ^ m l)
    have hs1 : (∑ m ∈ S \ (S ∩ T), g.coeff m * ∏ l : Fin K, v l ^ m l) = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      rcases Finset.mem_sdiff.mp hm with ⟨hms, hm_not⟩
      exact hsub m hms fun hmem => hm_not (Finset.mem_inter.mpr ⟨hms, hmem⟩)
    have hs2 : (∑ m ∈ T \ (S ∩ T), g.coeff m * ∏ l : Fin K, v l ^ m l) = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      rcases Finset.mem_sdiff.mp hm with ⟨hmT, hm_not⟩
      have hnot_supp : m ∉ S := fun hms => hm_not (Finset.mem_inter.mpr ⟨hms, hmT⟩)
      rw [notMem_support_iff.mp hnot_supp, zero_mul]
    rw [← h1, ← h2, hs1, hs2]
  rw [hsum_eq, Finset.sum_pair hm_ne, hprod_m₃₂, hprod_m₂₃]

private lemma eval_binary_pderiv_quintic {K : ℕ} {g : MvPolynomial (Fin K) (ZMod 7)}
    (hg : IsTournamentQuintic K g) {i j : Fin K} (hij : i ≠ j) (a b : ZMod 7) :
    eval (a • (Pi.single i (1 : ZMod 7) : Fin K → ZMod 7) +
      b • (Pi.single j (1 : ZMod 7) : Fin K → ZMod 7)) (pderiv i g) =
      3 * g.coeff (Finsupp.single i 3 + Finsupp.single j 2) * (a ^ 2 * b ^ 2) +
        2 * g.coeff (Finsupp.single i 2 + Finsupp.single j 3) * (a * b ^ 3) := by
  classical
  let d₂₂ : Fin K →₀ ℕ := Finsupp.single i 2 + Finsupp.single j 2
  let d₁₃ : Fin K →₀ ℕ := Finsupp.single i 1 + Finsupp.single j 3
  have hji : j ≠ i := Ne.symm hij
  have hd_ne : d₂₂ ≠ d₁₃ := by
    intro h
    have hi21 : d₂₂ i = d₁₃ i := congr_arg (· i) h
    simp [d₂₂, d₁₃, hji] at hi21
  let v : Fin K → ZMod 7 :=
    a • (Pi.single i (1 : ZMod 7) : Fin K → ZMod 7) +
      b • (Pi.single j (1 : ZMod 7) : Fin K → ZMod 7)
  have hv_i : v i = a := by simp [v, hij]
  have hv_j : v j = b := by simp [v, hji]
  have hv_other : ∀ l : Fin K, l ≠ i → l ≠ j → v l = 0 := by
    intro l hli hlj
    simp [v, Pi.single_eq_of_ne hli, Pi.single_eq_of_ne hlj]
  have hprod_d₂₂ : (∏ l : Fin K, v l ^ d₂₂ l) = a ^ 2 * b ^ 2 := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    have hrest : (∏ l ∈ (Finset.univ.erase i).erase j, v l ^ d₂₂ l) = 1 := by
      refine Finset.prod_eq_one fun l hl => ?_
      have hlj : j ≠ l := Ne.symm (Finset.mem_erase.mp hl).1
      have hli : i ≠ l := Ne.symm (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
      simp [d₂₂, hli, hlj]
    rw [hrest, mul_one]
    simp [d₂₂, hv_i, hv_j, hij, hji]
  have hprod_d₁₃ : (∏ l : Fin K, v l ^ d₁₃ l) = a * b ^ 3 := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    have hrest : (∏ l ∈ (Finset.univ.erase i).erase j, v l ^ d₁₃ l) = 1 := by
      refine Finset.prod_eq_one fun l hl => ?_
      have hlj : j ≠ l := Ne.symm (Finset.mem_erase.mp hl).1
      have hli : i ≠ l := Ne.symm (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
      simp [d₁₃, hli, hlj]
    rw [hrest, mul_one]
    simp [d₁₃, hv_i, hv_j, hij, hji]
  change eval v (pderiv i g) =
    3 * g.coeff (Finsupp.single i 3 + Finsupp.single j 2) * (a ^ 2 * b ^ 2) +
      2 * g.coeff (Finsupp.single i 2 + Finsupp.single j 3) * (a * b ^ 3)
  rw [eval_eq']
  have hder_hom : (pderiv i g).IsHomogeneous 4 := isHomogeneous_pderiv hg.1 i
  have hsub : ∀ d ∈ (pderiv i g).support, d ∉ ({d₂₂, d₁₃} : Finset (Fin K →₀ ℕ)) →
      (pderiv i g).coeff d * (∏ l : Fin K, v l ^ d l) = 0 := by
    intro d hd hnot
    have hex_l : ∃ l : Fin K, l ≠ i ∧ l ≠ j ∧ d l ≠ 0 := by
      by_contra hno'
      have hno : ∀ l : Fin K, l ≠ i → l ≠ j → d l = 0 := fun l h1 h2 =>
        by_contra fun h3 => hno' ⟨l, h1, h2, h3⟩
      have hd_ne0 : (pderiv i g).coeff d ≠ 0 := mem_support_iff.mp hd
      rw [coeff_pderiv] at hd_ne0
      have hm_supp : d + Finsupp.single i 1 ∈ g.support :=
        mem_support_iff.mpr fun h0 => hd_ne0 (by simp [h0])
      have hdeg4 : (∑ l : Fin K, d l) = 4 :=
        (finsupp_weight_one_eq_sum d).symm.trans (hder_hom (mem_support_iff.mp hd))
      have hsum_ij : d i + d j = 4 := by
        rw [← hdeg4, ← Finset.add_sum_erase Finset.univ d (Finset.mem_univ i),
          ← Finset.add_sum_erase (Finset.univ.erase i) d
            (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
        have h0 : (∑ l ∈ (Finset.univ.erase i).erase j, d l) = 0 := by
          refine Finset.sum_eq_zero fun l hl => ?_
          exact hno l (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1 (Finset.mem_erase.mp hl).1
        rw [h0, add_zero]
      have hmi_le : ((d + Finsupp.single i 1 : Fin K →₀ ℕ) i) ≤ 3 :=
        tournamentQuintic_deg_le_three hg hm_supp i
      have hmj_le : ((d + Finsupp.single i 1 : Fin K →₀ ℕ) j) ≤ 3 :=
        tournamentQuintic_deg_le_three hg hm_supp j
      simp only [Finsupp.add_apply, Finsupp.single_apply, ite_true, hij, ite_false] at hmi_le hmj_le
      have hcases : (d i = 2 ∧ d j = 2) ∨ (d i = 1 ∧ d j = 3) := by omega
      apply hnot
      rcases hcases with ⟨hi2, hj2⟩ | ⟨hi1, hj3⟩
      · refine Finset.mem_insert.mpr (Or.inl ?_)
        ext l
        by_cases hli : l = i
        · subst hli; simp [d₂₂, hi2, hji]
        · by_cases hlj : l = j
          · subst hlj; simp [d₂₂, hj2, hij]
          · simp [d₂₂, hno l hli hlj, Ne.symm hli, Ne.symm hlj]
      · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr ?_))
        ext l
        by_cases hli : l = i
        · subst hli; simp [d₁₃, hi1, hji]
        · by_cases hlj : l = j
          · subst hlj; simp [d₁₃, hj3, hij]
          · simp [d₁₃, hno l hli hlj, Ne.symm hli, Ne.symm hlj]
    rcases hex_l with ⟨l, hli, hlj, hdl⟩
    have hprod0 : (∏ r : Fin K, v r ^ d r) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ l) ?_
      rw [hv_other l hli hlj, zero_pow hdl]
    rw [hprod0, mul_zero]
  have hsum_eq :
      (∑ d ∈ (pderiv i g).support, (pderiv i g).coeff d * ∏ l : Fin K, v l ^ d l) =
        ∑ d ∈ ({d₂₂, d₁₃} : Finset (Fin K →₀ ℕ)),
          (pderiv i g).coeff d * ∏ l : Fin K, v l ^ d l := by
    let S := (pderiv i g).support
    let T : Finset (Fin K →₀ ℕ) := {d₂₂, d₁₃}
    have h1 := Finset.sum_sdiff (s₁ := S ∩ T) (s₂ := S) Finset.inter_subset_left
      (f := fun d => (pderiv i g).coeff d * ∏ l : Fin K, v l ^ d l)
    have h2 := Finset.sum_sdiff (s₁ := S ∩ T) (s₂ := T) Finset.inter_subset_right
      (f := fun d => (pderiv i g).coeff d * ∏ l : Fin K, v l ^ d l)
    have hs1 : (∑ d ∈ S \ (S ∩ T), (pderiv i g).coeff d * ∏ l : Fin K, v l ^ d l) = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      rcases Finset.mem_sdiff.mp hd with ⟨hds, hd_not⟩
      exact hsub d hds fun hmem => hd_not (Finset.mem_inter.mpr ⟨hds, hmem⟩)
    have hs2 : (∑ d ∈ T \ (S ∩ T), (pderiv i g).coeff d * ∏ l : Fin K, v l ^ d l) = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      rcases Finset.mem_sdiff.mp hd with ⟨hdT, hd_not⟩
      have hnot_supp : d ∉ S := fun hds => hd_not (Finset.mem_inter.mpr ⟨hds, hdT⟩)
      rw [notMem_support_iff.mp hnot_supp, zero_mul]
    rw [← h1, ← h2, hs1, hs2]
  rw [hsum_eq, Finset.sum_pair hd_ne, hprod_d₂₂, hprod_d₁₃, coeff_pderiv, coeff_pderiv]
  have hm1 : d₂₂ + Finsupp.single i 1 = Finsupp.single i 3 + Finsupp.single j 2 := by
    ext l
    simp only [d₂₂, Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> omega
  have hm2 : d₁₃ + Finsupp.single i 1 = Finsupp.single i 2 + Finsupp.single j 3 := by
    ext l
    simp only [d₁₃, Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> omega
  have hdi2 : d₂₂ i = 2 := by simp [d₂₂, hji]
  have hdi1 : d₁₃ i = 1 := by simp [d₁₃, hji]
  rw [hm1, hm2, hdi2, hdi1]
  push_cast
  ring

/-- **Binary Edge Monomial Dichotomy (Dumke Lemma 5)**:
For any `IsTournamentQuintic K g` and any `i ≠ j : Fin K`, among the two binary edge monomials
`x_i³ x_j²` and `x_i² x_j³` **exactly one** has non-zero coefficient in `g`. -/
theorem tournamentQuintic_edge_dichotomy {K : ℕ} {g : MvPolynomial (Fin K) (ZMod 7)}
    (hg : IsTournamentQuintic K g) {i j : Fin K} (hij : i ≠ j) :
    (g.coeff (Finsupp.single i 3 + Finsupp.single j 2) ≠ 0 ∧
      g.coeff (Finsupp.single i 2 + Finsupp.single j 3) = 0) ∨
    (g.coeff (Finsupp.single i 3 + Finsupp.single j 2) = 0 ∧
      g.coeff (Finsupp.single i 2 + Finsupp.single j 3) ≠ 0) := by
  let c₃₂ := g.coeff (Finsupp.single i 3 + Finsupp.single j 2)
  let c₂₃ := g.coeff (Finsupp.single i 2 + Finsupp.single j 3)
  have h_not_both_zero : ¬ (c₃₂ = 0 ∧ c₂₃ = 0) := by
    rintro ⟨h1, h2⟩
    apply hg.2.2.2 i j hij
    intro a b
    rw [eval_binary_combination_quintic hg hij a b]
    change c₃₂ * (a ^ 3 * b ^ 2) + c₂₃ * (a ^ 2 * b ^ 3) = 0
    simp [h1, h2]
  have h_not_both_nonzero : ¬ (c₃₂ ≠ 0 ∧ c₂₃ ≠ 0) := by
    rintro ⟨h1, h2⟩
    let v : Fin K → ZMod 7 :=
      (-c₂₃) • (Pi.single i (1 : ZMod 7) : Fin K → ZMod 7) +
        c₃₂ • (Pi.single j (1 : ZMod 7) : Fin K → ZMod 7)
    have hv_zero : eval v g = 0 := by
      dsimp only [v]
      rw [eval_binary_combination_quintic hg hij (-c₂₃) c₃₂]
      change c₃₂ * ((-c₂₃) ^ 3 * c₃₂ ^ 2) + c₂₃ * ((-c₂₃) ^ 2 * c₃₂ ^ 3) = 0
      ring
    have hder_zero : eval v (pderiv i g) = 0 := hg.2.1 v hv_zero i
    dsimp only [v] at hder_zero
    rw [eval_binary_pderiv_quintic hg hij (-c₂₃) c₃₂] at hder_zero
    have hprod_eq :
        3 * c₃₂ * ((-c₂₃) ^ 2 * c₃₂ ^ 2) + 2 * c₂₃ * ((-c₂₃) * c₃₂ ^ 3) = c₃₂ ^ 3 * c₂₃ ^ 2 := by
      ring
    change 3 * c₃₂ * ((-c₂₃) ^ 2 * c₃₂ ^ 2) + 2 * c₂₃ * ((-c₂₃) * c₃₂ ^ 3) = 0 at hder_zero
    rw [hprod_eq] at hder_zero
    exact mul_ne_zero (pow_ne_zero 3 h1) (pow_ne_zero 2 h2) hder_zero
  by_cases h1 : c₃₂ = 0
  · refine Or.inr ⟨h1, fun h2 => h_not_both_zero ⟨h1, h2⟩⟩
  · refine Or.inl ⟨h1, by_contra fun h2 => h_not_both_nonzero ⟨h1, h2⟩⟩

end TournamentMonomialStructure

section CanonicalShapesAndCertificateBridge

/-- Coordinate-hyperplane restriction setting the `r`-th variable of `P` to `0`. -/
noncomputable def dropCoord {K : ℕ} (r : Fin (K + 1))
    (P : MvPolynomial (Fin (K + 1)) (ZMod 7)) : MvPolynomial (Fin K) (ZMod 7) :=
  pullbackCols (fun j : Fin K => Pi.single (r.succAbove j) 1) P

/-- Restricting any `(K + 1)`-variable tournament quintic to `x_r = 0` produces a `K`-variable
tournament quintic. -/
theorem dropCoord_isTournamentQuintic {K : ℕ} (r : Fin (K + 1))
    {G : MvPolynomial (Fin (K + 1)) (ZMod 7)} (hG : IsTournamentQuintic (K + 1) G) :
    IsTournamentQuintic K (dropCoord r G) := by
  refine pullbackCols_isTournamentQuintic hG.1 hG.2.1 _ (fun j => hG.2.2.1 (r.succAbove j)) ?_
  intro j₁ j₂ hj
  exact hG.2.2.2 (r.succAbove j₁) (r.succAbove j₂) (Fin.succAbove_right_injective.ne hj)

/-- The four canonical 4-vertex tournament shapes `g₁, g₂, g₃, g₄` matching `shape_edges(1..4)` in
`certificates/quintic-artin-p7/verify.cpp`. -/
def CanonicalShape (s : Fin 4) (i j : Fin 4) : Bool :=
  match s.val with
  | 0 => decide ((i.val, j.val) ∈ [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])
  | 1 => decide ((i.val, j.val) ∈ [(0, 1), (2, 0), (0, 3), (1, 2), (1, 3), (2, 3)])
  | 2 => decide ((i.val, j.val) ∈ [(0, 1), (0, 2), (3, 0), (1, 2), (1, 3), (2, 3)])
  | _ => decide ((i.val, j.val) ∈ [(1, 0), (0, 2), (3, 0), (1, 2), (1, 3), (2, 3)])

/-- Exact 4-variable canonical tournament quintic predicate matching `verify.cpp` Stages 1–2:
homogeneous of degree `5`, nonsingular-zero-free over `𝔽₇`, coordinate degrees `≤ 3` (`x_i⁵` and
`x_i⁴ x_j` vanish), and non-zero binary edge coefficients oriented according to `CanonicalShape s`. -/
def HasCanonicalTournamentShape (s : Fin 4) (g : MvPolynomial (Fin 4) (ZMod 7)) : Prop :=
  g.IsHomogeneous 5 ∧
  (∀ x : Fin 4 → ZMod 7, eval x g = 0 → ∀ i : Fin 4, eval x (pderiv i g) = 0) ∧
  (∀ m ∈ g.support, ∀ i : Fin 4, m i ≤ 3) ∧
  (∀ i j : Fin 4, i ≠ j →
    if CanonicalShape s i j then
      g.coeff (Finsupp.single i 3 + Finsupp.single j 2) ≠ 0 ∧
        g.coeff (Finsupp.single i 2 + Finsupp.single j 3) = 0
    else
      g.coeff (Finsupp.single i 3 + Finsupp.single j 2) = 0 ∧
        g.coeff (Finsupp.single i 2 + Finsupp.single j 3) ≠ 0)

private def tournOfSixBits (b01 b02 b03 b12 b13 b23 : Bool) (i j : Fin 4) : Bool :=
  match i.val, j.val with
  | 0, 1 => b01
  | 1, 0 => !b01
  | 0, 2 => b02
  | 2, 0 => !b02
  | 0, 3 => b03
  | 3, 0 => !b03
  | 1, 2 => b12
  | 2, 1 => !b12
  | 1, 3 => b13
  | 3, 1 => !b13
  | 2, 3 => b23
  | 3, 2 => !b23
  | _, _ => false

private lemma six_bit_tournaments_classified :
    ∀ b01 b02 b03 b12 b13 b23 : Bool,
      ∃ (σ : Equiv.Perm (Fin 4)) (s : Fin 4),
        ∀ u v : Fin 4, u ≠ v →
          CanonicalShape s u v = tournOfSixBits b01 b02 b03 b12 b13 b23 (σ.symm u) (σ.symm v) := by
  decide

/-- Every 4-vertex tournament is isomorphic under `Equiv.Perm (Fin 4)` to one of the four canonical
shapes `CanonicalShape 0 .. CanonicalShape 3`. -/
theorem four_vertex_tournament_shapes (E : Fin 4 → Fin 4 → Bool)
    (hE : ∀ i j : Fin 4, i ≠ j → E j i = !E i j) :
    ∃ (σ : Equiv.Perm (Fin 4)) (s : Fin 4),
      ∀ u v : Fin 4, u ≠ v → CanonicalShape s u v = E (σ.symm u) (σ.symm v) := by
  obtain ⟨σ, s, hσs⟩ :=
    six_bit_tournaments_classified (E 0 1) (E 0 2) (E 0 3) (E 1 2) (E 1 3) (E 2 3)
  refine ⟨σ, s, fun u v huv => (hσs u v huv).trans ?_⟩
  have hne : σ.symm u ≠ σ.symm v := σ.symm.injective.ne huv
  revert hne
  generalize σ.symm u = i, σ.symm v = j
  intro hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · rfl
  · rfl
  · rfl
  · simpa [tournOfSixBits] using (hE 0 1 (by decide)).symm
  · exact (hij rfl).elim
  · rfl
  · rfl
  · simpa [tournOfSixBits] using (hE 0 2 (by decide)).symm
  · simpa [tournOfSixBits] using (hE 1 2 (by decide)).symm
  · exact (hij rfl).elim
  · rfl
  · simpa [tournOfSixBits] using (hE 0 3 (by decide)).symm
  · simpa [tournOfSixBits] using (hE 1 3 (by decide)).symm
  · simpa [tournOfSixBits] using (hE 2 3 (by decide)).symm
  · exact (hij rfl).elim

private lemma rename_eq_pullbackCols {K : ℕ} (σ : Equiv.Perm (Fin K))
    (P : MvPolynomial (Fin K) (ZMod 7)) :
    rename σ P = pullbackCols (fun j : Fin K => Pi.single (σ.symm j) 1) P := by
  have h1 := rename_pullbackCols σ (fun j : Fin K => (Pi.single j (1 : ZMod 7) : Fin K → ZMod 7)) P
  have hid : pullbackCols (fun j : Fin K => (Pi.single j (1 : ZMod 7) : Fin K → ZMod 7)) P = P := by
    have hhom : pullbackColsHom (fun j : Fin K => (Pi.single j (1 : ZMod 7) : Fin K → ZMod 7)) =
        RingHom.id _ := by
      apply ringHom_ext
      · intro c; simp [pullbackColsHom]
      · intro i
        simp only [pullbackColsHom, eval₂Hom_X', RingHom.id_apply]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Pi.single_eq_of_ne (Ne.symm hji)]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
    exact congr_fun (congr_arg DFunLike.coe hhom) P
  rw [hid] at h1
  exact h1

private lemma coeff_rename_perm {K : ℕ} (σ : Equiv.Perm (Fin K))
    (P : MvPolynomial (Fin K) (ZMod 7)) (m : Fin K →₀ ℕ) :
    (rename σ P).coeff m = P.coeff (m.mapDomain σ.symm) := by
  have hm : (m.mapDomain σ.symm).mapDomain σ = m := by
    rw [← Finsupp.mapDomain_comp]
    have hcomp : (σ : Fin K → Fin K) ∘ (σ.symm : Fin K → Fin K) = id := by
      ext x; simp
    rw [hcomp, Finsupp.mapDomain_id]
  conv_lhs => rw [← hm, coeff_rename_mapDomain σ σ.injective P (m.mapDomain σ.symm)]

private lemma mapDomain_perm_apply {K : ℕ} (τ : Equiv.Perm (Fin K))
    (m : Fin K →₀ ℕ) (x : Fin K) :
    (m.mapDomain τ) (τ x) = m x := by
  classical
  rw [Finsupp.mapDomain, Finsupp.sum_apply,
    Finsupp.sum_of_support_subset m (Finset.subset_univ _) _ (fun _ _ => by simp),
    Finset.sum_eq_single x]
  · simp
  · intro y _ hyx
    have hne : τ y ≠ τ x := τ.injective.ne hyx
    simp [hne]
  · intro hx; exact (hx (Finset.mem_univ x)).elim

/-- Every 4-variable tournament quintic maps under some coordinate permutation
`σ : Equiv.Perm (Fin 4)` to one of the four canonical tournament shapes `HasCanonicalTournamentShape s`. -/
theorem isTournamentQuintic_exists_canonical_perm
    {g : MvPolynomial (Fin 4) (ZMod 7)} (hg : IsTournamentQuintic 4 g) :
    ∃ (σ : Equiv.Perm (Fin 4)) (s : Fin 4), HasCanonicalTournamentShape s (rename σ g) := by
  classical
  let E : Fin 4 → Fin 4 → Bool := fun i j =>
    decide (g.coeff (Finsupp.single i 3 + Finsupp.single j 2) ≠ 0)
  have hE : ∀ i j : Fin 4, i ≠ j → E j i = !E i j := by
    intro i j hij
    dsimp only [E]
    rcases tournamentQuintic_edge_dichotomy hg hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h2' : g.coeff (Finsupp.single j 3 + Finsupp.single i 2) = 0 := by
        rwa [add_comm]
      simp [h1, h2']
    · have h2' : g.coeff (Finsupp.single j 3 + Finsupp.single i 2) ≠ 0 := by
        rwa [add_comm]
      simp [h1, h2']
  obtain ⟨σ, s, hσs⟩ := four_vertex_tournament_shapes E hE
  refine ⟨σ, s, ?_, ?_, ?_, ?_⟩
  · rw [rename_eq_pullbackCols]
    exact pullbackCols_isHomogeneous _ hg.1
  · rw [rename_eq_pullbackCols]
    exact pullbackCols_singular_of_singular _ hg.2.1
  · intro m hm u
    rw [mem_support_iff, coeff_rename_perm] at hm
    have hsupp : m.mapDomain σ.symm ∈ g.support := mem_support_iff.mpr hm
    have hle := tournamentQuintic_deg_le_three hg hsupp (σ.symm u)
    rwa [mapDomain_perm_apply σ.symm m u] at hle
  · intro u v huv
    have hne_symm : σ.symm u ≠ σ.symm v := σ.symm.injective.ne huv
    have hc32 : (rename σ g).coeff (Finsupp.single u 3 + Finsupp.single v 2) =
        g.coeff (Finsupp.single (σ.symm u) 3 + Finsupp.single (σ.symm v) 2) := by
      rw [coeff_rename_perm, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
        Finsupp.mapDomain_single]
    have hc23 : (rename σ g).coeff (Finsupp.single u 2 + Finsupp.single v 3) =
        g.coeff (Finsupp.single (σ.symm u) 2 + Finsupp.single (σ.symm v) 3) := by
      rw [coeff_rename_perm, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
        Finsupp.mapDomain_single]
    rw [hc32, hc23, hσs u v huv]
    rcases tournamentQuintic_edge_dichotomy hg hne_symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hE_true : E (σ.symm u) (σ.symm v) = true := decide_eq_true h1
      rw [hE_true]
      simp [h1, h2]
    · have hE_false : E (σ.symm u) (σ.symm v) = false := decide_eq_false (not_not.mpr h1)
      rw [hE_false]
      simp [h1, h2]

/-- Exact finite-field certificate verified by `certificates/quintic-artin-p7/verify.cpp`
(`quaternary_orbit_survivors = 4`, `quaternary_full_orbit_forms = 93312`,
`compatible_5face_gluings = 0`, `quinary_survivors = 0`):
no homogeneous quintic `G : MvPolynomial (Fin 5) (ZMod 7)` without nonsingular `𝔽₇`-zeros has all
five of its 4-variable coordinate-hyperplane restrictions `dropCoord r G` (`r : Fin 5`) equivalent
under `Equiv.Perm (Fin 4)` to canonical nonsingular-zero-free 4-variable tournament quintics. -/
def QuinaryCanonicalFaceObstruction7 : Prop :=
  ∀ G : MvPolynomial (Fin 5) (ZMod 7),
    G.IsHomogeneous 5 →
    (∀ x : Fin 5 → ZMod 7, eval x G = 0 → ∀ i : Fin 5, eval x (pderiv i G) = 0) →
    ¬ (∀ r : Fin 5, ∃ (σ : Equiv.Perm (Fin 4)) (s : Fin 4),
        HasCanonicalTournamentShape s (rename σ (dropCoord r G)))

/-- From `QuinaryCanonicalFaceObstruction7`, no 5-variable tournament quintic exists over `𝔽₇`. -/
theorem not_isTournamentQuintic_five_of_certificate
    (hcert : QuinaryCanonicalFaceObstruction7)
    (G : MvPolynomial (Fin 5) (ZMod 7)) :
    ¬ IsTournamentQuintic 5 G := by
  intro hG
  refine hcert G hG.1 hG.2.1 fun r => ?_
  exact isTournamentQuintic_exists_canonical_perm (dropCoord_isTournamentQuintic r hG)

/-- **Artin's Conjecture for Quintic Forms in `N ≥ 26` Variables over `ℚ₇`** (reduced to the
finite-field certificate `QuinaryCanonicalFaceObstruction7` checked by
`certificates/quintic-artin-p7`):
Every homogeneous quintic form `F : MvPolynomial (Fin N) ℚ_[7]` in `N ≥ 26` variables admits a
nontrivial `ℚ₇`-rational zero. -/
theorem padic_quintic_artin_seven_of_certificate
    (hcert : QuinaryCanonicalFaceObstruction7)
    {N : ℕ} (hN : 26 ≤ N) (F : MvPolynomial (Fin N) ℚ_[7]) (hF : F.IsHomogeneous 5) :
    ∃ x : Fin N → ℚ_[7], x ≠ 0 ∧ eval x F = 0 := by
  by_contra hno
  have haniso : ∀ x : Fin N → ℚ_[7], x ≠ 0 → eval x F ≠ 0 :=
    fun x hx h0 => hno ⟨x, hx, h0⟩
  obtain ⟨f, V, _, hf_hom, hf_sing, _, hV_max, hs_le⟩ :=
    exists_minimal_mod_p_quintic (p := 7) (by decide : 5 < 7) hN F hF haniso
  obtain ⟨z, _, _, hz_tourn⟩ :=
    exists_five_zero_clique hf_hom hf_sing hV_max hs_le
  exact not_isTournamentQuintic_five_of_certificate hcert (pullbackCols z f) hz_tourn

end CanonicalShapesAndCertificateBridge

end TruthMines.PadicQuinticArtin
