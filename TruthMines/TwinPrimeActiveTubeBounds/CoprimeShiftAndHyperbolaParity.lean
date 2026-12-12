import TruthMines.TwinPrimeActiveTubeBounds.Defs
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Pi

/-!
# Coprime Shifted Divisor Laws, Hyperbola Semiprime Annihilation, and Rough-Window Parity Bridges

Establishes three arithmetic engines connecting prime pairs `(p, p + 2h)` and Goldbach pairs
`(p, 2N - p)` to divisor distributions and Liouville parity:

1. **Exact CRT ternary divisor-pair distribution and Selberg diagonalization on `(n, n + shift)`**:
   for any finite set `P` of odd primes coprime to `shift`, shifted divisor supports `(D_P(n),
   D_P(n + shift))` are disjoint and attain every disjoint pair `(A, B)` on exactly
   `∏_{p ∈ P \ (A ∪ B)} (p - 2)` residues modulo `Q = ∏_{p ∈ P} p`. Every nonempty joint fiber
   `D_P(n) ∪ D_P(n + shift) = S` has zero signed parity `∑ (-1)^{|D_P(n)|} = 0`, and quadratic
   sieve moments over `{0, …, Q - 1}` diagonalize with sharp minimum `∏_{p ∈ P} (p - 2)`.
2. **Hyperbola divisor-count semiprime annihilator `4 - τ(m)` and Bombieri even-parity barrier**:
   `4 - τ(m)` equals `+2` on primes, `0` on distinct semiprimes `p q`, and `≤ 0` on every
   non-square composite `m ≥ 2`, yielding a weighted divisor-expectation criterion for twin primes
   and binary Goldbach alongside the pointwise obstruction `(4 - τ(m)) (1 + λ(m)) ≤ 0` on all
   non-squares `m ≥ 2`.
3. **Rough-window pigeonhole and sub-unity Liouville bias equivalence for binary Goldbach**:
   reflection symmetry on the `z`-rough pair window `S_z(2N)` yields the universal pigeonhole lower
   bound `#goldbach ≥ 2 C_z(2N) - |S_z(2N)|`, the exact three-class decomposition and binary Chowla
   relation whenever `2N ≤ z^3`, and an exact non-weakening equivalence between Goldbach pairs in
   `S_z(2N)` and sub-unity conditional Liouville alignment `∑ λ(2N - p) < C_z(2N)`.
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.TwinPrimeActiveTubeBounds

/-! ## Part I: Coprime shifted divisor-pair CRT law and arithmetic Selberg diagonalization -/

lemma sieveModulus_pos {P : Finset ℕ} {shift : ℕ} (hP : IsOddCoprimePrimeSet P shift) :
    0 < sieveModulus P := by
  unfold sieveModulus
  exact Finset.prod_pos (fun p hp => (hP p hp).1.pos)

/-- For primes in `P` coprime to `shift`, no prime in `P` can divide both `n` and `n + shift`,
so `shiftedDivisorPairFiber P shift A B` is empty whenever `A` and `B` overlap. -/
theorem shiftedDivisorPairFiber_eq_empty_of_not_disjoint {P : Finset ℕ} {shift : ℕ}
    (hP : IsOddCoprimePrimeSet P shift) {A B : Finset ℕ} (hAB : ¬ Disjoint A B) :
    shiftedDivisorPairFiber P shift A B = ∅ := by
  rw [Finset.not_disjoint_iff] at hAB
  rcases hAB with ⟨p, hpA, hpB⟩
  rw [Finset.eq_empty_iff_forall_notMem]
  intro n hn
  simp only [shiftedDivisorPairFiber, Finset.mem_filter] at hn
  rw [← hn.2.1] at hpA
  rw [← hn.2.2] at hpB
  simp only [primeDivisorSupport, Finset.mem_filter] at hpA hpB
  have hdvd : p ∣ shift := (Nat.dvd_add_right hpA.2).mp hpB.2
  exact (hP p hpA.1).2.2 hdvd

lemma coprime_prime_sieveModulus {q : ℕ} {P : Finset ℕ}
    (hq : Nat.Prime q) (hP : ∀ p ∈ P, Nat.Prime p) (hqP : q ∉ P) :
    Nat.Coprime q (sieveModulus P) := by
  unfold sieveModulus
  refine Nat.Coprime.prod_right (fun p hp => ?_)
  rw [hq.coprime_iff_not_dvd]
  intro hdvd
  have heq : q = p := ((hP p hp).dvd_iff_eq hq.ne_one).mp hdvd |>.symm
  exact hqP (heq ▸ hp)

lemma primeDivisorSupport_add_mul_modulus {P : Finset ℕ} (r j : ℕ) :
    primeDivisorSupport P (r + sieveModulus P * j) = primeDivisorSupport P r := by
  ext p
  simp only [primeDivisorSupport, Finset.mem_filter, and_congr_right_iff]
  intro hp
  have hdvdM : p ∣ sieveModulus P := Finset.dvd_prod_of_mem _ hp
  have hdvd_mul : p ∣ sieveModulus P * j := dvd_mul_of_dvd_left hdvdM j
  exact Nat.dvd_add_self_right.mpr hdvd_mul |> fun _ =>
    ⟨fun h => (Nat.dvd_add_left hdvd_mul).mp h, fun h => dvd_add h hdvd_mul⟩

/-- Over a single `q`-step arithmetic progression `r + M * j` (`0 ≤ j < q`) with `gcd(q, M) = 1`
and `q ∤ shift`, there is a unique index `j` divisible by `q`, a unique distinct index `j` whose
shift `r + M * j + shift` is divisible by `q`, and `q - 2` indices avoiding `q` on both. -/
lemma card_step_residues_div_cases {q M shift r : ℕ}
    (hq : Nat.Prime q) (hq_ge : 1 + 2 ≤ q) (hcop : Nat.Coprime q M) (hshift : ¬ (q ∣ shift)) :
    ((Finset.range q).filter (fun j => q ∣ (r + M * j) ∧ ¬ (q ∣ (r + M * j + shift)))).card = 1 ∧
    ((Finset.range q).filter (fun j => ¬ (q ∣ (r + M * j)) ∧ q ∣ (r + M * j + shift))).card = 1 ∧
    ((Finset.range q).filter
      (fun j => ¬ (q ∣ (r + M * j)) ∧ ¬ (q ∣ (r + M * j + shift)))).card = q - 2 := by
  have hq_pos : 0 < q := hq.pos
  -- Bijection `j ↦ (s + M * j) % q` on `Finset.range q` for any `s`.
  have unique_zero_mod : ∀ s : ℕ,
      ((Finset.range q).filter (fun j => q ∣ (s + M * j))).card = 1 := by
    intro s
    let f : ℕ → ℕ := fun j => (s + M * j) % q
    have hinj : Set.InjOn f (Finset.range q) := by
      have aux : ∀ a b : ℕ, a < q → b < q → f a = f b → a ≤ b → a = b := by
        intro a b _ hb hab hle
        have hle_val : s + M * a ≤ s + M * b :=
          Nat.add_le_add_left (Nat.mul_le_mul_left M hle) s
        have hdvd_diff : q ∣ (s + M * b) - (s + M * a) :=
          (Nat.modEq_iff_dvd' hle_val).mp hab
        have hdiff_eq : (s + M * b) - (s + M * a) = M * (b - a) := by
          rw [Nat.add_sub_add_left, ← Nat.mul_sub_left_distrib]
        rw [hdiff_eq] at hdvd_diff
        have hdvd_ba : q ∣ (b - a) := hcop.dvd_of_dvd_mul_left hdvd_diff
        have hlt : b - a < q := Nat.lt_of_le_of_lt (Nat.sub_le b a) hb
        have hzero : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_ba hlt
        omega
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_range] at ha hb
      rcases le_total a b with hle | hle
      · exact aux a b ha hb hab hle
      · exact (aux b a hb ha hab.symm hle).symm
    have himg_sub : (Finset.range q).image f ⊆ Finset.range q := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      exact Finset.mem_range.mpr (Nat.mod_lt _ hq_pos)
    have himg_eq : (Finset.range q).image f = Finset.range q :=
      Finset.eq_of_subset_of_card_le himg_sub (by rw [Finset.card_image_of_injOn hinj])
    have hmem0 : 0 ∈ (Finset.range q).image f := by
      rw [himg_eq]; exact Finset.mem_range.mpr hq_pos
    rcases Finset.mem_image.mp hmem0 with ⟨j₀, hj₀, hfj₀⟩
    have hfilt_eq : (Finset.range q).filter (fun j => q ∣ (s + M * j)) = {j₀} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hj, hdvd⟩
        have hfj : f j = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
        exact hinj hj hj₀ (hfj.trans hfj₀.symm)
      · rintro rfl
        exact ⟨hj₀, Nat.dvd_iff_mod_eq_zero.mpr hfj₀⟩
    rw [hfilt_eq, Finset.card_singleton]
  have h1 : ((Finset.range q).filter
      (fun j => q ∣ (r + M * j) ∧ ¬ (q ∣ (r + M * j + shift)))).card = 1 := by
    have heq : (Finset.range q).filter (fun j => q ∣ (r + M * j) ∧ ¬ (q ∣ (r + M * j + shift))) =
        (Finset.range q).filter (fun j => q ∣ (r + M * j)) := by
      ext j
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro _
      exact ⟨fun h => h.1, fun h => ⟨h, fun h2 => hshift ((Nat.dvd_add_right h).mp h2)⟩⟩
    rw [heq]
    exact unique_zero_mod r
  have h2 : ((Finset.range q).filter
      (fun j => ¬ (q ∣ (r + M * j)) ∧ q ∣ (r + M * j + shift))).card = 1 := by
    have heq : (Finset.range q).filter (fun j => ¬ (q ∣ (r + M * j)) ∧ q ∣ (r + M * j + shift)) =
        (Finset.range q).filter (fun j => q ∣ ((r + shift) + M * j)) := by
      ext j
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro _
      have hrw : r + M * j + shift = (r + shift) + M * j := by ring
      rw [hrw]
      exact ⟨fun h => h.2, fun h => ⟨fun h1 => hshift ((Nat.dvd_add_right h1).mp (hrw ▸ h)), h⟩⟩
    rw [heq]
    exact unique_zero_mod (r + shift)
  refine ⟨h1, h2, ?_⟩
  let S₁ := (Finset.range q).filter (fun j => q ∣ (r + M * j) ∧ ¬ (q ∣ (r + M * j + shift)))
  let S₂ := (Finset.range q).filter (fun j => ¬ (q ∣ (r + M * j)) ∧ q ∣ (r + M * j + shift))
  let S₃ := (Finset.range q).filter (fun j => ¬ (q ∣ (r + M * j)) ∧ ¬ (q ∣ (r + M * j + shift)))
  have hdisj12 : Disjoint S₁ S₂ :=
    Finset.disjoint_filter.mpr (fun _ _ hA hB => hB.1 hA.1)
  have hdisj12_3 : Disjoint (S₁ ∪ S₂) S₃ := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_filter.mpr (fun _ _ hA hC => hC.1 hA.1),
           Finset.disjoint_filter.mpr (fun _ _ hB hC => hC.2 hB.2)⟩
  have hunion : (S₁ ∪ S₂) ∪ S₃ = Finset.range q := by
    ext j
    simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨hj, _⟩ | ⟨hj, _⟩) | ⟨hj, _⟩) <;> exact hj
    · intro hj
      by_cases ha : q ∣ (r + M * j)
      · have hb : ¬ (q ∣ (r + M * j + shift)) := fun hb => hshift ((Nat.dvd_add_right ha).mp hb)
        exact Or.inl (Or.inl ⟨hj, ha, hb⟩)
      · by_cases hb : q ∣ (r + M * j + shift)
        · exact Or.inl (Or.inr ⟨hj, ha, hb⟩)
        · exact Or.inr ⟨hj, ha, hb⟩
  have hcard_tot : ((S₁ ∪ S₂) ∪ S₃).card = q := by rw [hunion, Finset.card_range]
  rw [Finset.card_union_of_disjoint hdisj12_3, Finset.card_union_of_disjoint hdisj12] at hcard_tot
  change S₃.card = q - 2
  have : S₁.card = 1 := h1
  have : S₂.card = 1 := h2
  omega

/-- **Exact CRT Ternary Divisor-Pair Distribution on Genuine Shifted Pairs `(n, n + shift)`**:
for any finite set `P` of odd primes coprime to `shift` and any disjoint subsets `A, B ⊆ P`,
the number of `n < ∏_{p ∈ P} p` with `D_P(n) = A` and `D_P(n + shift) = B` equals
`∏_{p ∈ P \ (A ∪ B)} (p - 2)`. -/
theorem card_shiftedDivisorPairFiber_eq_prod :
    ∀ {P : Finset ℕ} {shift : ℕ}, IsOddCoprimePrimeSet P shift →
      ∀ {A B : Finset ℕ}, A ⊆ P → B ⊆ P → Disjoint A B →
        (shiftedDivisorPairFiber P shift A B).card = ∏ p ∈ P \ (A ∪ B), (p - 2) := by
  intro P
  induction P using Finset.induction_on with
  | empty =>
      intro shift _ A B hA hB _
      rw [Finset.subset_empty] at hA hB
      subst hA; subst hB
      simp [shiftedDivisorPairFiber, sieveModulus, primeDivisorSupport]
  | @insert q P' hqP ih =>
      intro shift hP A B hA hB hAB
      have hP' : IsOddCoprimePrimeSet P' shift :=
        fun p hp => hP p (Finset.mem_insert_of_mem hp)
      have hq_info := hP q (Finset.mem_insert_self q P')
      let M : ℕ := sieveModulus P'
      have hM_pos : 0 < M := sieveModulus_pos hP'
      have hmod_insert : sieveModulus (insert q P') = q * M := by
        unfold sieveModulus M
        exact Finset.prod_insert hqP
      have hcop : Nat.Coprime q M :=
        coprime_prime_sieveModulus hq_info.1 (fun p hp => (hP' p hp).1) hqP
      let A' : Finset ℕ := A.erase q
      let B' : Finset ℕ := B.erase q
      have hA' : A' ⊆ P' := by
        intro x hx
        rcases Finset.mem_erase.mp hx with ⟨hxq, hxA⟩
        rcases Finset.mem_insert.mp (hA hxA) with rfl | hxP'
        · exact (hxq rfl).elim
        · exact hxP'
      have hB' : B' ⊆ P' := by
        intro x hx
        rcases Finset.mem_erase.mp hx with ⟨hxq, hxB⟩
        rcases Finset.mem_insert.mp (hB hxB) with rfl | hxP'
        · exact (hxq rfl).elim
        · exact hxP'
      have hAB' : Disjoint A' B' :=
        Disjoint.mono (Finset.erase_subset q A) (Finset.erase_subset q B) hAB
      have hih := ih hP' hA' hB' hAB'
      -- Map pairs `(r, j) ∈ shiftedDivisorPairFiber P' shift A' B' ×ˢ valid_j(r)` onto the fiber.
      let qCond : ℕ → Prop := fun n =>
        (q ∣ n ↔ q ∈ A) ∧ (q ∣ (n + shift) ↔ q ∈ B)
      classical
      let Jset : ℕ → Finset ℕ := fun r =>
        (Finset.range q).filter (fun j => qCond (r + M * j))
      have hJcard : ∀ r : ℕ, (Jset r).card =
          if q ∈ A ∪ B then 1 else q - 2 := by
        intro r
        have hstep := card_step_residues_div_cases hq_info.1 hq_info.2.1 hcop (r := r) hq_info.2.2
        by_cases hqA : q ∈ A
        · have hqB : q ∉ B := Finset.disjoint_left.mp hAB hqA
          have hmem : q ∈ A ∪ B := Finset.mem_union_left B hqA
          rw [ite_eq_left_of_eq_true _ _ (eq_true hmem)]
          have heq : Jset r = (Finset.range q).filter
              (fun j => q ∣ (r + M * j) ∧ ¬ (q ∣ (r + M * j + shift))) := by
            ext j; simp [Jset, qCond, hqA, hqB]
          rw [heq]; exact hstep.1
        · by_cases hqB : q ∈ B
          · have hmem : q ∈ A ∪ B := Finset.mem_union_right A hqB
            rw [ite_eq_left_of_eq_true _ _ (eq_true hmem)]
            have heq : Jset r = (Finset.range q).filter
                (fun j => ¬ (q ∣ (r + M * j)) ∧ q ∣ (r + M * j + shift)) := by
              ext j; simp [Jset, qCond, hqA, hqB]
            rw [heq]; exact hstep.2.1
          · have hmem : q ∉ A ∪ B := by simp [hqA, hqB]
            rw [ite_eq_right_of_eq_false _ _ (eq_false hmem)]
            have heq : Jset r = (Finset.range q).filter
                (fun j => ¬ (q ∣ (r + M * j)) ∧ ¬ (q ∣ (r + M * j + shift))) := by
              ext j; simp [Jset, qCond, hqA, hqB]
            rw [heq]; exact hstep.2.2
      -- Establish bijection between `(shiftedDivisorPairFiber P' shift A' B').sigma Jset`
      -- and `shiftedDivisorPairFiber (insert q P') shift A B`.
      have hcard_sigma :
          ((shiftedDivisorPairFiber P' shift A' B').sigma Jset).card =
            (shiftedDivisorPairFiber (insert q P') shift A B).card := by
        refine Finset.card_bij (fun p _ => p.1 + M * p.2) ?_ ?_ ?_
        · intro ⟨r, j⟩ hp
          simp only [Finset.mem_sigma, shiftedDivisorPairFiber, Finset.mem_filter,
            Finset.mem_range, Jset] at hp ⊢
          rcases hp with ⟨⟨hr_lt, hrA', hrB'⟩, hj_lt, hj_q⟩
          refine ⟨?_, ?_, ?_⟩
          · rw [hmod_insert]
            calc r + M * j < M + M * j := Nat.add_lt_add_right hr_lt _
              _ = M * (j + 1) := by ring
              _ ≤ M * q := Nat.mul_le_mul_left M (Nat.succ_le_of_lt hj_lt)
              _ = q * M := Nat.mul_comm M q
          · ext p
            simp only [primeDivisorSupport, Finset.mem_filter, Finset.mem_insert]
            rcases eq_or_ne p q with rfl | hpq
            · exact ⟨fun h => hj_q.1.mp h.2, fun h => ⟨Or.inl rfl, hj_q.1.mpr h⟩⟩
            · have hpA_iff : p ∈ A ↔ p ∈ A' := by simp [A', hpq]
              rw [hpA_iff, ← hrA']
              have hdiv_eq : p ∈ primeDivisorSupport P' (r + M * j) ↔ p ∈ primeDivisorSupport P' r := by
                rw [primeDivisorSupport_add_mul_modulus]
              rw [← hdiv_eq]
              simp [primeDivisorSupport, hpq]
          · ext p
            simp only [primeDivisorSupport, Finset.mem_filter, Finset.mem_insert]
            rcases eq_or_ne p q with rfl | hpq
            · exact ⟨fun h => hj_q.2.mp h.2, fun h => ⟨Or.inl rfl, hj_q.2.mpr h⟩⟩
            · have hpB_iff : p ∈ B ↔ p ∈ B' := by simp [B', hpq]
              rw [hpB_iff, ← hrB']
              have hshift_rw : r + M * j + shift = (r + shift) + M * j := by ring
              rw [hshift_rw]
              have hdiv_eq : p ∈ primeDivisorSupport P' ((r + shift) + M * j) ↔
                  p ∈ primeDivisorSupport P' (r + shift) := by
                rw [primeDivisorSupport_add_mul_modulus]
              rw [← hdiv_eq]
              simp [primeDivisorSupport, hpq]
        · intro ⟨r₁, j₁⟩ hp₁ ⟨r₂, j₂⟩ hp₂ heq
          simp only [Finset.mem_sigma, shiftedDivisorPairFiber, Finset.mem_filter,
            Finset.mem_range] at hp₁ hp₂
          have hmod_eq : (r₁ + M * j₁) % M = (r₂ + M * j₂) % M := congrArg (· % M) heq
          rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt hp₁.1.1, Nat.mod_eq_of_lt hp₂.1.1] at hmod_eq
          subst hmod_eq
          have hj_eq : j₁ = j₂ := Nat.eq_of_mul_eq_mul_left hM_pos (Nat.add_left_cancel heq)
          subst hj_eq
          rfl
        · intro n hn
          simp only [shiftedDivisorPairFiber, Finset.mem_filter, Finset.mem_range] at hn
          rcases hn with ⟨hn_lt, hnA, hnB⟩
          let r := n % M
          let j := n / M
          have hdecomp : r + M * j = n := Nat.mod_add_div n M
          have hr_lt : r < M := Nat.mod_lt n hM_pos
          have hj_lt : j < q := by
            rw [hmod_insert] at hn_lt
            exact (Nat.div_lt_iff_lt_mul hM_pos).mpr hn_lt
          refine ⟨⟨r, j⟩, ?_, hdecomp⟩
          simp only [Finset.mem_sigma, shiftedDivisorPairFiber, Finset.mem_filter,
            Finset.mem_range, Jset]
          refine ⟨⟨hr_lt, ?_, ?_⟩, hj_lt, ?_⟩
          · rw [← primeDivisorSupport_add_mul_modulus (P := P') r j, hdecomp]
            ext p
            simp only [A', Finset.mem_erase, ← hnA, primeDivisorSupport, Finset.mem_filter,
              Finset.mem_insert]
            constructor
            · rintro ⟨hpP', hp_n⟩
              exact ⟨fun hpq => hqP (hpq ▸ hpP'), Or.inr hpP', hp_n⟩
            · rintro ⟨hpq, hp_ins, hp_n⟩
              exact ⟨hp_ins.resolve_left hpq, hp_n⟩
          · have hshift_rw : (r + shift) + M * j = n + shift := by omega
            rw [← primeDivisorSupport_add_mul_modulus (P := P') (r + shift) j, hshift_rw]
            ext p
            simp only [B', Finset.mem_erase, ← hnB, primeDivisorSupport, Finset.mem_filter,
              Finset.mem_insert]
            constructor
            · rintro ⟨hpP', hp_n⟩
              exact ⟨fun hpq => hqP (hpq ▸ hpP'), Or.inr hpP', hp_n⟩
            · rintro ⟨hpq, hp_ins, hp_n⟩
              exact ⟨hp_ins.resolve_left hpq, hp_n⟩
          · rw [hdecomp]
            constructor
            · rw [← hnA]; simp [primeDivisorSupport]
            · rw [← hnB]; simp [primeDivisorSupport]
      rw [← hcard_sigma, Finset.card_sigma]
      simp_rw [hJcard]
      rw [Finset.sum_const, smul_eq_mul, hih]
      have hsdiff_eq : P' \ (A' ∪ B') = (insert q P' \ (A ∪ B)).erase q := by
        ext p
        simp only [A', B', Finset.mem_sdiff, Finset.mem_union, Finset.mem_erase,
          Finset.mem_insert]
        constructor
        · rintro ⟨hpP', hnot⟩
          have hpq : p ≠ q := fun h => hqP (h ▸ hpP')
          refine ⟨hpq, Or.inr hpP', ?_⟩
          rintro (hpA | hpB)
          · exact hnot (Or.inl ⟨hpq, hpA⟩)
          · exact hnot (Or.inr ⟨hpq, hpB⟩)
        · rintro ⟨hpq, hp_ins, hnot⟩
          refine ⟨hp_ins.resolve_left hpq, ?_⟩
          rintro (⟨_, hpA⟩ | ⟨_, hpB⟩)
          · exact hnot (Or.inl hpA)
          · exact hnot (Or.inr hpB)
      by_cases hqAB : q ∈ A ∪ B
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hqAB), mul_one, hsdiff_eq]
        have hq_not_sdiff : q ∉ insert q P' \ (A ∪ B) := by simp [hqAB]
        rw [Finset.erase_eq_of_notMem hq_not_sdiff]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hqAB), hsdiff_eq]
        have hq_in_sdiff : q ∈ insert q P' \ (A ∪ B) := by simp [hqAB]
        rw [mul_comm, ← Finset.mul_prod_erase _ _ hq_in_sdiff]

/-- Exact cardinality `(2 ^ |S|) * ∏_{p ∈ P \ S} (p - 2)` of every joint prime-divisor fiber
`D_P(n) ∪ D_P(n + shift) = S` (`S ⊆ P`). -/
theorem card_jointShiftedDivisorFiber_eq {P : Finset ℕ} {shift : ℕ}
    (hP : IsOddCoprimePrimeSet P shift) {S : Finset ℕ} (hS : S ⊆ P) :
    (jointShiftedDivisorFiber P shift S).card =
      (2 ^ S.card) * ∏ p ∈ P \ S, (p - 2) := by
  have hpart : jointShiftedDivisorFiber P shift S =
      S.powerset.biUnion (fun A => shiftedDivisorPairFiber P shift A (S \ A)) := by
    ext n
    simp only [jointShiftedDivisorFiber, shiftedDivisorPairFiber, Finset.mem_biUnion,
      Finset.mem_powerset, Finset.mem_filter]
    constructor
    · rintro ⟨hn_lt, hunion⟩
      refine ⟨primeDivisorSupport P n, ?_, hn_lt, rfl, ?_⟩
      · rw [← hunion]; exact Finset.subset_union_left
      · have hdisj : Disjoint (primeDivisorSupport P n) (primeDivisorSupport P (n + shift)) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [primeDivisorSupport, Finset.mem_filter] at hp1 hp2
          exact (hP p hp1.1).2.2 ((Nat.dvd_add_right hp1.2).mp hp2.2)
        rw [← hunion, Finset.union_sdiff_cancel_left hdisj]
    · rintro ⟨A, hAS, hn_lt, hA_eq, hB_eq⟩
      refine ⟨hn_lt, ?_⟩
      rw [hA_eq, hB_eq, Finset.union_sdiff_of_subset hAS]
  rw [hpart, Finset.card_biUnion]
  · have hterm : ∀ A ∈ S.powerset,
        (shiftedDivisorPairFiber P shift A (S \ A)).card = ∏ p ∈ P \ S, (p - 2) := by
      intro A hAS
      rw [Finset.mem_powerset] at hAS
      rw [card_shiftedDivisorPairFiber_eq_prod hP (hAS.trans hS)
        (Finset.sdiff_subset.trans hS) disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset hAS]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powerset, smul_eq_mul]
  · intro A₁ _ A₂ _ hne
    refine Finset.disjoint_filter.mpr (fun n _ h1 h2 => hne ?_)
    rw [← h1.1, ← h2.1]

/-- **Exact Coprime Splitting Parity Balance**: on every nonempty joint prime-divisor fiber
`D_P(n) ∪ D_P(n + shift) = S` (`S ⊆ P`, `S.Nonempty`), the `2^{|S|}` arithmetic CRT splittings
cancel identically in signed prime-divisor parity:
`∑_{n ∈ jointFiber S} (-1)^{|D_P(n)|} = 0`. -/
theorem sum_signedParity_jointShiftedDivisorFiber_eq_zero {P : Finset ℕ} {shift : ℕ}
    (hP : IsOddCoprimePrimeSet P shift) {S : Finset ℕ} (hS : S ⊆ P) (hne : S.Nonempty) :
    ∑ n ∈ jointShiftedDivisorFiber P shift S,
      ((-1 : ℤ) ^ (primeDivisorSupport P n).card) = 0 := by
  have hpart : jointShiftedDivisorFiber P shift S =
      S.powerset.biUnion (fun A => shiftedDivisorPairFiber P shift A (S \ A)) := by
    ext n
    simp only [jointShiftedDivisorFiber, shiftedDivisorPairFiber, Finset.mem_biUnion,
      Finset.mem_powerset, Finset.mem_filter]
    constructor
    · rintro ⟨hn_lt, hunion⟩
      refine ⟨primeDivisorSupport P n, ?_, hn_lt, rfl, ?_⟩
      · rw [← hunion]; exact Finset.subset_union_left
      · have hdisj : Disjoint (primeDivisorSupport P n) (primeDivisorSupport P (n + shift)) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [primeDivisorSupport, Finset.mem_filter] at hp1 hp2
          exact (hP p hp1.1).2.2 ((Nat.dvd_add_right hp1.2).mp hp2.2)
        rw [← hunion, Finset.union_sdiff_cancel_left hdisj]
    · rintro ⟨A, hAS, hn_lt, hA_eq, hB_eq⟩
      exact ⟨hn_lt, by rw [hA_eq, hB_eq, Finset.union_sdiff_of_subset hAS]⟩
  rw [hpart, Finset.sum_biUnion]
  · have hinner : ∀ A ∈ S.powerset,
        (∑ n ∈ shiftedDivisorPairFiber P shift A (S \ A),
          ((-1 : ℤ) ^ (primeDivisorSupport P n).card)) =
        ((-1 : ℤ) ^ A.card) * ((∏ p ∈ P \ S, (p - 2) : ℕ) : ℤ) := by
      intro A hAS
      rw [Finset.mem_powerset] at hAS
      have hconst : ∀ n ∈ shiftedDivisorPairFiber P shift A (S \ A),
          ((-1 : ℤ) ^ (primeDivisorSupport P n).card) = (-1 : ℤ) ^ A.card := by
        intro n hn
        simp only [shiftedDivisorPairFiber, Finset.mem_filter] at hn
        rw [hn.2.1]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const,
        card_shiftedDivisorPairFiber_eq_prod hP (hAS.trans hS)
          (Finset.sdiff_subset.trans hS) disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset hAS, nsmul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
    have hbinom : ∑ A ∈ S.powerset, ((-1 : ℤ) ^ A.card) = 0 := by
      have hprod := Finset.prod_one_add (s := S) (f := fun _ : ℕ => (-1 : ℤ))
      have hzero : ∏ _x ∈ S, (1 + (-1 : ℤ)) = 0 := by
        rcases hne with ⟨x₀, hx₀⟩
        exact Finset.prod_eq_zero hx₀ (by ring)
      rw [hzero] at hprod
      simpa using hprod.symm
    rw [hbinom, zero_mul]
  · intro A₁ _ A₂ _ hne_A
    refine Finset.disjoint_filter.mpr (fun n _ h1 h2 => hne_A ?_)
    rw [← h1.1, ← h2.1]

/-- Exact super-level divisor count: for any `U ⊆ P`, the number of `n < Q` whose joint shifted
prime support `D_P(n) ∪ D_P(n + shift)` contains `U` is `(2 ^ |U|) * ∏_{p ∈ P \ U} p`. -/
theorem card_jointSupport_superset_eq {P : Finset ℕ} {shift : ℕ}
    (hP : IsOddCoprimePrimeSet P shift) {U : Finset ℕ} (hU : U ⊆ P) :
    ((Finset.range (sieveModulus P)).filter
      (fun n => U ⊆ primeDivisorSupport P n ∪ primeDivisorSupport P (n + shift))).card =
      (2 ^ U.card) * ∏ p ∈ P \ U, p := by
  have hpart : (Finset.range (sieveModulus P)).filter
      (fun n => U ⊆ primeDivisorSupport P n ∪ primeDivisorSupport P (n + shift)) =
      (P \ U).powerset.biUnion (fun V => jointShiftedDivisorFiber P shift (U ∪ V)) := by
    ext n
    simp only [jointShiftedDivisorFiber, Finset.mem_biUnion, Finset.mem_powerset,
      Finset.mem_filter]
    constructor
    · rintro ⟨hn_lt, hU_sub⟩
      let S := primeDivisorSupport P n ∪ primeDivisorSupport P (n + shift)
      have hSP : S ⊆ P := Finset.union_subset
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      refine ⟨S \ U, Finset.sdiff_subset_sdiff hSP (Finset.Subset.refl U), hn_lt, ?_⟩
      exact (Finset.union_sdiff_of_subset hU_sub).symm
    · rintro ⟨V, _, hn_lt, hunion⟩
      exact ⟨hn_lt, hunion ▸ Finset.subset_union_left⟩
  rw [hpart, Finset.card_biUnion]
  · have hterm : ∀ V ∈ (P \ U).powerset,
        (jointShiftedDivisorFiber P shift (U ∪ V)).card =
          (2 ^ U.card) * ((2 ^ V.card) * ∏ p ∈ (P \ U) \ V, (p - 2)) := by
      intro V hV
      rw [Finset.mem_powerset] at hV
      have hUV : U ∪ V ⊆ P := Finset.union_subset hU (hV.trans Finset.sdiff_subset)
      have hdisj : Disjoint U V := Disjoint.mono_right hV disjoint_sdiff_self_right
      rw [card_jointShiftedDivisorFiber_eq hP hUV, Finset.card_union_of_disjoint hdisj,
        pow_add, mul_assoc, Finset.sdiff_union_distrib]
      have : P \ U ∩ (P \ V) = (P \ U) \ V := by
        ext p; simp; tauto
      rw [this]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    congr 1
    -- Expand `∏_{p ∈ P \ U} (2 + (p - 2)) = ∑_{V ⊆ P \ U} 2^{|V|} ∏_{p ∈ (P \ U) \ V} (p - 2)`.
    have hexpand : ∏ p ∈ P \ U, (2 + (p - 2)) =
        ∑ V ∈ (P \ U).powerset, (∏ _p ∈ V, 2) * ∏ p ∈ (P \ U) \ V, (p - 2) :=
      Finset.prod_add (fun _ => 2) (fun p => p - 2) (P \ U)
    have hlhs : ∏ p ∈ P \ U, (2 + (p - 2)) = ∏ p ∈ P \ U, p := by
      refine Finset.prod_congr rfl (fun p hp => ?_)
      have hge := (hP p (Finset.sdiff_subset hp)).2.1
      omega
    rw [← hlhs, hexpand]
    refine Finset.sum_congr rfl (fun V _ => ?_)
    simp
  · intro V₁ hV₁ V₂ hV₂ hne
    simp only [Finset.mem_coe, Finset.mem_powerset] at hV₁ hV₂
    refine Finset.disjoint_filter.mpr (fun n _ h1 h2 => hne ?_)
    have hd1 : Disjoint U V₁ := Disjoint.mono_right hV₁ disjoint_sdiff_self_right
    have hd2 : Disjoint U V₂ := Disjoint.mono_right hV₂ disjoint_sdiff_self_right
    have heq : U ∪ V₁ = U ∪ V₂ := h1.symm.trans h2
    have := congrArg (· \ U) heq
    rwa [Finset.union_sdiff_cancel_left hd1, Finset.union_sdiff_cancel_left hd2] at this

/-- Möbius-transformed Selberg coordinates on subsets `R ⊆ P` for the genuine shifted-pair
divisor distribution: `ξ(R) = ∑_{R ⊆ T ⊆ P} λ(T) ∏_{p ∈ T} (2 / p)`. -/
noncomputable def shiftedSelbergTransform (P : Finset ℕ) (lam : Finset ℕ → ℝ)
    (R : Finset ℕ) : ℝ :=
  ∑ T ∈ P.powerset.filter (fun T => R ⊆ T),
    lam T * ∏ p ∈ T, ((2 : ℝ) / (p : ℝ))

/-- **Exact Arithmetic Shift-`shift` Selberg Quadratic-Form Diagonalization**:
transfers the quadratic divisor-sum second moment over the genuine arithmetic period
`n ∈ {0, …, Q - 1}` (`Q = ∏_{p ∈ P} p`) into the diagonal sum of squares of
`shiftedSelbergTransform P lam`. -/
theorem shiftedPair_selberg_diagonalization {P : Finset ℕ} {shift : ℕ}
    (hP : IsOddCoprimePrimeSet P shift) (lam : Finset ℕ → ℝ) :
    (∑ n ∈ Finset.range (sieveModulus P),
      (∑ T ∈ (primeDivisorSupport P n ∪ primeDivisorSupport P (n + shift)).powerset, lam T) ^ 2) =
      (sieveModulus P : ℝ) *
        ∑ R ∈ P.powerset,
          (∏ p ∈ R, (((p : ℝ) - 2) / 2)) * (shiftedSelbergTransform P lam R) ^ 2 := by
  have hQ_pos : ∀ p ∈ P, (p : ℝ) ≠ 0 :=
    fun p hp => Nat.cast_ne_zero.mpr (hP p hp).1.ne_zero
  -- Rewrite inner sum over `T ∈ P.powerset` gated by `T ⊆ D_P(n) ∪ D_P(n + shift)`.
  have hinner_rw : ∀ n : ℕ,
      (∑ T ∈ (primeDivisorSupport P n ∪ primeDivisorSupport P (n + shift)).powerset, lam T) =
      ∑ T ∈ P.powerset,
        if T ⊆ primeDivisorSupport P n ∪ primeDivisorSupport P (n + shift) then lam T else 0 := by
    intro n
    have hsub : primeDivisorSupport P n ∪ primeDivisorSupport P (n + shift) ⊆ P :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext T
    simp only [Finset.mem_powerset, Finset.mem_filter]
    exact ⟨fun h => ⟨h.trans hsub, h⟩, fun h => h.2⟩
  simp_rw [hinner_rw, sq, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext T₁
    rw [Finset.sum_comm]
  have hpair : ∀ T₁ ∈ P.powerset, ∀ T₂ ∈ P.powerset,
      (∑ x ∈ Finset.range (sieveModulus P),
        (if T₁ ⊆ primeDivisorSupport P x ∪ primeDivisorSupport P (x + shift) then lam T₁ else 0) *
        (if T₂ ⊆ primeDivisorSupport P x ∪ primeDivisorSupport P (x + shift) then lam T₂ else 0)) =
      lam T₁ * lam T₂ * ((2 : ℝ) ^ (T₁ ∪ T₂).card * ∏ p ∈ P \ (T₁ ∪ T₂), (p : ℝ)) := by
    intro T₁ hT₁ T₂ hT₂
    rw [Finset.mem_powerset] at hT₁ hT₂
    have hite : ∀ x : ℕ,
        (if T₁ ⊆ primeDivisorSupport P x ∪ primeDivisorSupport P (x + shift) then lam T₁ else 0) *
        (if T₂ ⊆ primeDivisorSupport P x ∪ primeDivisorSupport P (x + shift) then lam T₂ else 0) =
        if T₁ ∪ T₂ ⊆ primeDivisorSupport P x ∪ primeDivisorSupport P (x + shift)
        then lam T₁ * lam T₂ else 0 := by
      intro x
      by_cases h1 : T₁ ⊆ primeDivisorSupport P x ∪ primeDivisorSupport P (x + shift) <;>
      by_cases h2 : T₂ ⊆ primeDivisorSupport P x ∪ primeDivisorSupport P (x + shift)
      · have hu : T₁ ∪ T₂ ⊆ _ := Finset.union_subset h1 h2
        simp [h1, h2, hu]
      · have hu : ¬ (T₁ ∪ T₂ ⊆ _) := fun h => h2 (Finset.subset_union_right.trans h)
        simp [h1, h2, hu]
      · have hu : ¬ (T₁ ∪ T₂ ⊆ _) := fun h => h1 (Finset.subset_union_left.trans h)
        simp [h1, h2, hu]
      · have hu : ¬ (T₁ ∪ T₂ ⊆ _) := fun h => h1 (Finset.subset_union_left.trans h)
        simp [h1, h2, hu]
    simp_rw [hite, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [card_jointSupport_superset_eq hP (Finset.union_subset hT₁ hT₂)]
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun T₁ hT₁ => Finset.sum_congr rfl (fun T₂ hT₂ => hpair T₁ hT₁ T₂ hT₂))]
  -- Rewrite `(2 : ℝ)^{|T₁ ∪ T₂|} * ∏_{P \ (T₁ ∪ T₂)} p` as
  -- `Q * (∏_{T₁} 2/p) * (∏_{T₂} 2/p) * ∑_{R ⊆ T₁ ∩ T₂} ∏_{R} (p - 2)/2`.
  have hfactor : ∀ T₁ ∈ P.powerset, ∀ T₂ ∈ P.powerset,
      ((2 : ℝ) ^ (T₁ ∪ T₂).card * ∏ p ∈ P \ (T₁ ∪ T₂), (p : ℝ)) =
      (sieveModulus P : ℝ) * (∏ p ∈ T₁, ((2 : ℝ) / (p : ℝ))) *
        (∏ p ∈ T₂, ((2 : ℝ) / (p : ℝ))) *
        ∑ R ∈ (T₁ ∩ T₂).powerset, ∏ p ∈ R, (((p : ℝ) - 2) / 2) := by
    intro T₁ hT₁ T₂ hT₂
    rw [Finset.mem_powerset] at hT₁ hT₂
    have hUV : T₁ ∪ T₂ ⊆ P := Finset.union_subset hT₁ hT₂
    have hQ_split : (sieveModulus P : ℝ) =
        (∏ p ∈ T₁ ∪ T₂, (p : ℝ)) * ∏ p ∈ P \ (T₁ ∪ T₂), (p : ℝ) := by
      unfold sieveModulus
      push_cast
      rw [← Finset.prod_sdiff hUV, mul_comm]
    have hsum_R : ∑ R ∈ (T₁ ∩ T₂).powerset, ∏ p ∈ R, (((p : ℝ) - 2) / 2) =
        ∏ p ∈ T₁ ∩ T₂, ((p : ℝ) / 2) := by
      rw [← Finset.prod_one_add]
      refine Finset.prod_congr rfl (fun p _ => ?_)
      ring
    rw [hsum_R, hQ_split]
    have hprod_inter : (∏ p ∈ T₁, ((2 : ℝ) / (p : ℝ))) * (∏ p ∈ T₂, ((2 : ℝ) / (p : ℝ))) *
        (∏ p ∈ T₁ ∩ T₂, ((p : ℝ) / 2)) = ∏ p ∈ T₁ ∪ T₂, ((2 : ℝ) / (p : ℝ)) := by
      have hu := Finset.prod_union_inter (s₁ := T₁) (s₂ := T₂)
        (f := fun p => (2 : ℝ) / (p : ℝ))
      have hcancel : (∏ p ∈ T₁ ∩ T₂, ((2 : ℝ) / (p : ℝ))) *
          (∏ p ∈ T₁ ∩ T₂, ((p : ℝ) / 2)) = 1 := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one (fun p hp => ?_)
        have hp0 : (p : ℝ) ≠ 0 := hQ_pos p (hT₁ (Finset.mem_of_mem_inter_left hp))
        field_simp [hp0]
      calc (∏ p ∈ T₁, ((2 : ℝ) / (p : ℝ))) * (∏ p ∈ T₂, ((2 : ℝ) / (p : ℝ))) *
              (∏ p ∈ T₁ ∩ T₂, ((p : ℝ) / 2))
          = (∏ p ∈ T₁ ∪ T₂, ((2 : ℝ) / (p : ℝ))) *
              ((∏ p ∈ T₁ ∩ T₂, ((2 : ℝ) / (p : ℝ))) * (∏ p ∈ T₁ ∩ T₂, ((p : ℝ) / 2))) := by
                rw [← mul_assoc, hu]
        _ = ∏ p ∈ T₁ ∪ T₂, ((2 : ℝ) / (p : ℝ)) := by rw [hcancel, mul_one]
    have hprod_two : (∏ p ∈ T₁ ∪ T₂, (p : ℝ)) * (∏ p ∈ T₁ ∪ T₂, ((2 : ℝ) / (p : ℝ))) =
        (2 : ℝ) ^ (T₁ ∪ T₂).card := by
      rw [← Finset.prod_mul_distrib]
      have h2 : ∀ p ∈ T₁ ∪ T₂, (p : ℝ) * ((2 : ℝ) / (p : ℝ)) = 2 := by
        intro p hp
        have hp0 : (p : ℝ) ≠ 0 := hQ_pos p (hUV hp)
        field_simp [hp0]
      rw [Finset.prod_congr rfl h2, Finset.prod_const]
    calc (2 : ℝ) ^ (T₁ ∪ T₂).card * ∏ p ∈ P \ (T₁ ∪ T₂), (p : ℝ)
        = (∏ p ∈ T₁ ∪ T₂, (p : ℝ)) * (∏ p ∈ T₁ ∪ T₂, ((2 : ℝ) / (p : ℝ))) *
            ∏ p ∈ P \ (T₁ ∪ T₂), (p : ℝ) := by rw [hprod_two]
      _ = (∏ p ∈ T₁ ∪ T₂, (p : ℝ)) * (∏ p ∈ P \ (T₁ ∪ T₂), (p : ℝ)) *
            ((∏ p ∈ T₁, ((2 : ℝ) / (p : ℝ))) * (∏ p ∈ T₂, ((2 : ℝ) / (p : ℝ))) *
              ∏ p ∈ T₁ ∩ T₂, ((p : ℝ) / 2)) := by rw [hprod_inter]; ring
      _ = _ := by ring
  -- Exchange sums over `(T₁, T₂)` and `R ∈ P.powerset`.
  trans (∑ T₁ ∈ P.powerset, ∑ T₂ ∈ P.powerset,
    (sieveModulus P : ℝ) *
      (lam T₁ * ∏ p ∈ T₁, ((2 : ℝ) / (p : ℝ))) *
      (lam T₂ * ∏ p ∈ T₂, ((2 : ℝ) / (p : ℝ))) *
      ∑ R ∈ P.powerset,
        if R ⊆ T₁ ∧ R ⊆ T₂ then ∏ p ∈ R, (((p : ℝ) - 2) / 2) else 0)
  · refine Finset.sum_congr rfl (fun T₁ hT₁ => Finset.sum_congr rfl (fun T₂ hT₂ => ?_))
    rw [hfactor T₁ hT₁ T₂ hT₂]
    have hr_rw : ∑ R ∈ (T₁ ∩ T₂).powerset, ∏ p ∈ R, (((p : ℝ) - 2) / 2) =
        ∑ R ∈ P.powerset, if R ⊆ T₁ ∧ R ⊆ T₂ then ∏ p ∈ R, (((p : ℝ) - 2) / 2) else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext R
      simp only [Finset.mem_powerset, Finset.subset_inter_iff, Finset.mem_filter]
      rw [Finset.mem_powerset] at hT₁
      exact ⟨fun h => ⟨h.1.trans hT₁, h⟩, fun h => h.2⟩
    rw [hr_rw]; ring
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext T₂
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun R _ => ?_)
    have hsplit_ite : ∀ T₁ T₂ : Finset ℕ,
        (sieveModulus P : ℝ) * (lam T₁ * ∏ p ∈ T₁, ((2 : ℝ) / (p : ℝ))) *
          (lam T₂ * ∏ p ∈ T₂, ((2 : ℝ) / (p : ℝ))) *
          (if R ⊆ T₁ ∧ R ⊆ T₂ then ∏ p ∈ R, (((p : ℝ) - 2) / 2) else 0) =
        (sieveModulus P : ℝ) * ((∏ p ∈ R, (((p : ℝ) - 2) / 2)) *
          ((if R ⊆ T₁ then lam T₁ * ∏ p ∈ T₁, ((2 : ℝ) / (p : ℝ)) else 0) *
           (if R ⊆ T₂ then lam T₂ * ∏ p ∈ T₂, ((2 : ℝ) / (p : ℝ)) else 0))) := by
      intro T₁ T₂
      by_cases h1 : R ⊆ T₁ <;> by_cases h2 : R ⊆ T₂
      · simp [h1, h2]; ring
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    simp_rw [hsplit_ite]
    simp_rw [← Finset.mul_sum]
    congr 2
    simp_rw [← Finset.sum_mul]
    rw [← Finset.mul_sum]
    simp_rw [← Finset.sum_filter]
    rfl

/-- **Sharp Arithmetic Shift-`shift` Selberg Sieve Lower Bound**:
for every divisor weight `lam : Finset ℕ → ℝ` normalized by `lam ∅ = 1`, the quadratic divisor-sum
second moment over `{0, …, Q - 1}` is at least `∏_{p ∈ P} (p - 2)`. -/
theorem shiftedPair_selberg_lower_bound {P : Finset ℕ} {shift : ℕ}
    (hP : IsOddCoprimePrimeSet P shift) (lam : Finset ℕ → ℝ) (hnorm : lam ∅ = 1) :
    (∏ p ∈ P, ((p : ℝ) - 2)) ≤
      ∑ n ∈ Finset.range (sieveModulus P),
        (∑ T ∈ (primeDivisorSupport P n ∪ primeDivisorSupport P (n + shift)).powerset,
          lam T) ^ 2 := by
  rw [shiftedPair_selberg_diagonalization hP lam]
  have hmob : ∑ R ∈ P.powerset, ((-1 : ℝ) ^ R.card) * shiftedSelbergTransform P lam R = 1 := by
    unfold shiftedSelbergTransform
    simp_rw [Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
    have hexch : ∑ R ∈ P.powerset, ∑ T ∈ P.powerset,
        (if R ⊆ T then ((-1 : ℝ) ^ R.card) * (lam T * ∏ p ∈ T, ((2 : ℝ) / (p : ℝ))) else 0) =
      ∑ T ∈ P.powerset, (lam T * ∏ p ∈ T, ((2 : ℝ) / (p : ℝ))) *
        ∑ R ∈ T.powerset, ((-1 : ℝ) ^ R.card) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun T hT => ?_)
      rw [Finset.mem_powerset] at hT
      rw [Finset.mul_sum]
      rw [← Finset.sum_filter]
      have hpow : P.powerset.filter (fun R => R ⊆ T) = T.powerset := by
        ext R
        simp only [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨fun h => h.2, fun h => ⟨h.trans hT, h⟩⟩
      rw [hpow]
      refine Finset.sum_congr rfl (fun R _ => by ring)
    rw [hexch]
    have hvanish : ∀ T ∈ P.powerset,
        (lam T * ∏ p ∈ T, ((2 : ℝ) / (p : ℝ))) * (∑ R ∈ T.powerset, ((-1 : ℝ) ^ R.card)) =
        if T = ∅ then lam ∅ else 0 := by
      intro T _
      by_cases hT : T = ∅
      · subst hT; simp
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hT)]
        have hne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hT
        have hprod := Finset.prod_one_add (s := T) (f := fun _ : ℕ => (-1 : ℝ))
        rcases hne with ⟨x₀, hx₀⟩
        have hz : ∏ _x ∈ T, (1 + (-1 : ℝ)) = 0 := Finset.prod_eq_zero hx₀ (by ring)
        rw [hz] at hprod
        have hsum0 : ∑ R ∈ T.powerset, ((-1 : ℝ) ^ R.card) = 0 := by
          simpa using hprod.symm
        rw [hsum0, mul_zero]
    rw [Finset.sum_congr rfl hvanish, ← Finset.sum_filter]
    have hfilt : P.powerset.filter (fun T => T = ∅) = {∅} := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ Finset.empty_subset P, h⟩⟩
    rw [hfilt, Finset.sum_singleton, hnorm]
  let w : Finset ℕ → ℝ := fun R => ∏ p ∈ R, (((p : ℝ) - 2) / 2)
  have hw_pos : ∀ R ∈ P.powerset, 0 < w R := by
    intro R hR
    rw [Finset.mem_powerset] at hR
    refine Finset.prod_pos (fun p hp => ?_)
    have hge : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP p (hR hp)).2.1
    linarith
  let A_sum : ℝ := ∑ R ∈ P.powerset, w R * (shiftedSelbergTransform P lam R) ^ 2
  let B_sum : ℝ := ∑ R ∈ P.powerset, (w R)⁻¹
  have hinv_sum : B_sum = (sieveModulus P : ℝ) / ∏ p ∈ P, ((p : ℝ) - 2) := by
    dsimp [B_sum]
    have hinv_R : ∀ R ∈ P.powerset, (w R)⁻¹ = ∏ p ∈ R, ((2 : ℝ) / ((p : ℝ) - 2)) := by
      intro R _
      dsimp [w]
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl (fun p _ => by simp [inv_div])
    rw [Finset.sum_congr rfl hinv_R, ← Finset.prod_one_add]
    have hstep : ∀ p ∈ P, 1 + (2 : ℝ) / ((p : ℝ) - 2) = (p : ℝ) / ((p : ℝ) - 2) := by
      intro p hp
      have hge : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP p hp).2.1
      have hne : (p : ℝ) - 2 ≠ 0 := by linarith
      field_simp [hne]; ring
    rw [Finset.prod_congr rfl hstep, Finset.prod_div_distrib]
    unfold sieveModulus
    push_cast
    rfl
  have hprod_p_sub_pos : 0 < ∏ p ∈ P, ((p : ℝ) - 2) := by
    refine Finset.prod_pos (fun p hp => ?_)
    have hge : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP p hp).2.1
    linarith
  have hQ_real_pos : 0 < (sieveModulus P : ℝ) := by exact_mod_cast sieveModulus_pos hP
  have hB_pos : 0 < B_sum := by
    rw [hinv_sum]; exact div_pos hQ_real_pos hprod_p_sub_pos
  have hcs : 1 ≤ A_sum * B_sum := by
    have hnonneg : 0 ≤ ∑ R ∈ P.powerset,
        w R * (shiftedSelbergTransform P lam R -
          ((-1 : ℝ) ^ R.card) / (w R * B_sum)) ^ 2 := by
      refine Finset.sum_nonneg (fun R hR => mul_nonneg (hw_pos R hR).le (sq_nonneg _))
    have hexp : ∀ R ∈ P.powerset,
        w R * (shiftedSelbergTransform P lam R -
          ((-1 : ℝ) ^ R.card) / (w R * B_sum)) ^ 2 =
        w R * (shiftedSelbergTransform P lam R) ^ 2 -
          (2 / B_sum) * (((-1 : ℝ) ^ R.card) * shiftedSelbergTransform P lam R) +
          (1 / B_sum ^ 2) * (w R)⁻¹ := by
      intro R hR
      have hw0 : w R ≠ 0 := (hw_pos R hR).ne'
      have hB0 : B_sum ≠ 0 := hB_pos.ne'
      have hpm : ((-1 : ℝ) ^ R.card) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      field_simp [hw0, hB0]
      nlinarith [hpm]
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hmob, mul_one] at hnonneg
    have hnonneg' : 0 ≤ A_sum - 2 / B_sum + (1 / B_sum ^ 2) * B_sum := hnonneg
    have hsimp : (1 / B_sum ^ 2) * B_sum = 1 / B_sum := by
      field_simp [hB_pos.ne']
    rw [hsimp] at hnonneg'
    have hsub_eq : - (2 / B_sum) + 1 / B_sum = - (1 / B_sum) := by
      field_simp [hB_pos.ne']; ring
    have hge_inv : 1 / B_sum ≤ A_sum := by linarith
    have := mul_le_mul_of_nonneg_right hge_inv hB_pos.le
    rwa [one_div_mul_cancel hB_pos.ne'] at this
  rw [hinv_sum] at hcs
  have hmul := mul_le_mul_of_nonneg_right hcs hprod_p_sub_pos.le
  rw [one_mul, mul_div_assoc', div_mul_cancel₀ _ hprod_p_sub_pos.ne'] at hmul
  change ∏ p ∈ P, ((p : ℝ) - 2) ≤ (sieveModulus P : ℝ) * A_sum
  linarith

/-! ## Part II: Hyperbola divisor-count semiprime annihilator `4 - τ(m)` and parity barrier -/

/-- Number of positive divisors `τ(m) = (Nat.divisors m).card`. -/
def divisorCount (m : ℕ) : ℕ :=
  m.divisors.card

/-- Semiprime-annihilating hyperbola divisor detector `4 - τ(m)`. -/
def hyperbolaParityDetector (m : ℕ) : ℤ :=
  4 - (divisorCount m : ℤ)

/-- Liouville parity sign `λ(m) = (-1)^{Ω(m)}`. -/
def liouvilleSign (m : ℕ) : ℤ :=
  (-1 : ℤ) ^ m.primeFactorsList.length

lemma divisorCount_prime {p : ℕ} (hp : Nat.Prime p) :
    divisorCount p = 2 := by
  simp [divisorCount, hp.divisors, Finset.card_pair hp.ne_one.symm]

/-- On every prime `p`, the hyperbola detector equals `+2`. -/
theorem hyperbolaParityDetector_prime {p : ℕ} (hp : Nat.Prime p) :
    hyperbolaParityDetector p = 2 := by
  simp [hyperbolaParityDetector, divisorCount_prime hp]

/-- On every squarefree semiprime `p * q` (`p ≠ q` both prime), `τ(p * q) = 4` and the hyperbola
detector vanishes identically (`4 - τ(p * q) = 0`), annihilating semiprimes without parity loss. -/
theorem hyperbolaParityDetector_semiprime_eq_zero {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q) :
    hyperbolaParityDetector (p * q) = 0 := by
  have hcop : Nat.Coprime p q := (hp.coprime_iff_not_dvd).mpr (fun hd =>
    hne (((hq.dvd_iff_eq hp.ne_one).mp hd).symm))
  have hdiv_eq : (p * q).divisors = {1, p, q, p * q} := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    have hpq_ne0 : p * q ≠ 0 := mul_ne_zero hp.ne_zero hq.ne_zero
    constructor
    · rintro ⟨hdvd, _⟩
      by_cases hpd : p ∣ d
      · rcases hpd with ⟨c, rfl⟩
        have hc_q : c ∣ q := (mul_dvd_mul_iff_left hp.ne_zero).mp hdvd
        rcases hq.eq_one_or_self_of_dvd c hc_q with rfl | rfl
        · exact Or.inr (Or.inl (mul_one p))
        · exact Or.inr (Or.inr (Or.inr rfl))
      · have hcop_dp : Nat.Coprime d p :=
          ((hp.coprime_iff_not_dvd).mpr hpd).symm
        have hd_q : d ∣ q := hcop_dp.dvd_of_dvd_mul_left hdvd
        rcases hq.eq_one_or_self_of_dvd d hd_q with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
    · rintro (hd | hd | hd | hd) <;> rw [hd]
      · exact ⟨one_dvd _, hpq_ne0⟩
      · exact ⟨dvd_mul_right p q, hpq_ne0⟩
      · exact ⟨dvd_mul_left q p, hpq_ne0⟩
      · exact ⟨dvd_rfl, hpq_ne0⟩
  have h1 : (1 : ℕ) ∉ ({p, q, p * q} : Finset ℕ) := by
    have := hp.two_le; have := hq.two_le
    have : 2 ≤ p * q := by nlinarith
    simp; omega
  have h2 : p ∉ ({q, p * q} : Finset ℕ) := by
    have : p < p * q := lt_mul_of_one_lt_right hp.pos hq.one_lt
    simp [hne, this.ne]
  have h3 : q ∉ ({p * q} : Finset ℕ) := by
    have : q < p * q := lt_mul_of_one_lt_left hq.pos hp.one_lt
    simp [this.ne]
  have hcard : divisorCount (p * q) = 4 := by
    unfold divisorCount
    rw [hdiv_eq, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h3, Finset.card_singleton]
  simp [hyperbolaParityDetector, hcard]

/-- Every non-square composite integer `m ≥ 2` has at least four positive divisors
`{1, minFac m, m / minFac m, m}`. -/
theorem divisorCount_ge_four_of_composite_not_sq {m : ℕ}
    (hm : 2 ≤ m) (hnotp : ¬ Nat.Prime m) (hnotsq : ¬ IsSquare m) :
    4 ≤ divisorCount m := by
  let p := m.minFac
  have hp : Nat.Prime p := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ m := Nat.minFac_dvd m
  let k := m / p
  have hpk : p * k = m := Nat.mul_div_cancel' hp_dvd
  have hk_gt1 : 1 < k := by
    by_contra hle
    push Not at hle
    interval_cases k
    · omega
    · rw [mul_one] at hpk
      exact hnotp (hpk ▸ hp)
  have hp_gt1 : 1 < p := hp.one_lt
  have hpk_ne : p ≠ k := by
    intro heq
    apply hnotsq
    refine ⟨p, ?_⟩
    rw [← hpk, heq]
  have hp_lt_m : p < m := by
    rw [← hpk]
    exact lt_mul_of_one_lt_right hp.pos hk_gt1
  have hk_lt_m : k < m := by
    rw [← hpk]
    exact lt_mul_of_one_lt_left (by omega) hp_gt1
  have hm_ne0 : m ≠ 0 := by omega
  let S : Finset ℕ := {1, p, k, m}
  have hS_sub : S ⊆ m.divisors := by
    intro d hd
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_divisors]
    refine ⟨?_, hm_ne0⟩
    rcases hd with rfl | rfl | rfl | rfl
    · exact one_dvd m
    · exact hp_dvd
    · exact ⟨p, by rw [mul_comm, hpk]⟩
    · exact dvd_rfl
  have h1 : (1 : ℕ) ∉ ({p, k, m} : Finset ℕ) := by simp; omega
  have h2 : p ∉ ({k, m} : Finset ℕ) := by simp [hpk_ne, hp_lt_m.ne]
  have h3 : k ∉ ({m} : Finset ℕ) := by simp [hk_lt_m.ne]
  have hS_card : S.card = 4 := by
    dsimp [S]
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h3, Finset.card_singleton]
  rw [← hS_card]
  exact Finset.card_le_card hS_sub

lemma divisorCount_ge_three_of_sq {m : ℕ} (hm : 2 ≤ m) (hsq : IsSquare m) :
    3 ≤ divisorCount m := by
  rcases hsq with ⟨r, hr_eq⟩
  subst hr_eq
  have hr : 2 ≤ r := by nlinarith
  have hm_ne0 : r * r ≠ 0 := by positivity
  let S : Finset ℕ := {1, r, r * r}
  have hS_sub : S ⊆ (r * r).divisors := by
    intro d hd
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_divisors]
    refine ⟨?_, hm_ne0⟩
    rcases hd with hd | hd | hd
    · rw [hd]; exact one_dvd _
    · rw [hd]; exact ⟨r, rfl⟩
    · rw [hd]
  have h1 : (1 : ℕ) ∉ ({r, r * r} : Finset ℕ) := by
    simp; constructor <;> nlinarith
  have h2 : r ∉ ({r * r} : Finset ℕ) := by
    simp; nlinarith
  have hS_card : S.card = 3 := by
    dsimp [S]
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_singleton]
  rw [← hS_card]
  exact Finset.card_le_card hS_sub

/-- Universal pointwise prime lower bound via `4 - τ(m)`: for every `m ≥ 2`,
`4 - τ(m) ≤ 2 · 1_{Prime}(m) + 1_{IsSquare}(m)`. -/
theorem hyperbolaParityDetector_le_two_prime_add_sq {m : ℕ}
    [Decidable (IsSquare m)] (hm : 2 ≤ m) :
    hyperbolaParityDetector m ≤
      (if Nat.Prime m then (2 : ℤ) else 0) + (if IsSquare m then 1 else 0) := by
  by_cases hp : Nat.Prime m
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hp), hyperbolaParityDetector_prime hp]
    by_cases hsq : IsSquare m <;> simp [hsq]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hp), zero_add]
    by_cases hsq : IsSquare m
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hsq)]
      have hge := divisorCount_ge_three_of_sq hm hsq
      unfold hyperbolaParityDetector
      omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      have hge := divisorCount_ge_four_of_composite_not_sq hm hp hsq
      unfold hyperbolaParityDetector
      omega

/-- **Weighted Divisor-Expectation Criterion for Shifted Prime Pairs `(p, p + shift)`**:
if a non-negative weight `w : ℕ → ℝ` on shifted primes `p + shift` (`p ∈ S`, `p` prime, `shift ≥ 1`)
achieves `∑_{p ∈ S} (4 - τ(p + shift)) w(p + shift) > ∑_{p ∈ S, IsSquare(p + shift)} w(p + shift)`,
then `S` contains at least one prime `p` whose shift `p + shift` is also prime. -/
theorem exists_prime_shift_of_weighted_divisor_lt_four
    [DecidablePred (IsSquare : ℕ → Prop)] {S : Finset ℕ} {shift : ℕ}
    (hS_prime : ∀ p ∈ S, Nat.Prime p) (hshift : 1 ≤ shift)
    (w : ℕ → ℝ) (hw : ∀ m : ℕ, 0 ≤ w m)
    (hstrict :
      (∑ p ∈ S, if IsSquare (p + shift) then w (p + shift) else 0) <
        ∑ p ∈ S, (hyperbolaParityDetector (p + shift) : ℝ) * w (p + shift)) :
    ∃ p ∈ S, Nat.Prime p ∧ Nat.Prime (p + shift) := by
  by_contra hnone
  push Not at hnone
  have hle : ∑ p ∈ S, (hyperbolaParityDetector (p + shift) : ℝ) * w (p + shift) ≤
      ∑ p ∈ S, if IsSquare (p + shift) then w (p + shift) else 0 := by
    refine Finset.sum_le_sum (fun p hp => ?_)
    have hp_pr : Nat.Prime p := hS_prime p hp
    have hnot_pr : ¬ Nat.Prime (p + shift) := hnone p hp hp_pr
    have hm2 : 2 ≤ p + shift := by have := hp_pr.two_le; omega
    have hpt := hyperbolaParityDetector_le_two_prime_add_sq hm2
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot_pr), zero_add] at hpt
    have hpt_real : (hyperbolaParityDetector (p + shift) : ℝ) ≤
        if IsSquare (p + shift) then (1 : ℝ) else 0 := by
      by_cases hsq : IsSquare (p + shift)
      · simp only [hsq, ↓reduceIte] at hpt ⊢
        exact_mod_cast hpt
      · simp only [hsq, ↓reduceIte] at hpt ⊢
        exact_mod_cast hpt
    have hmul := mul_le_mul_of_nonneg_right hpt_real (hw (p + shift))
    by_cases hsq : IsSquare (p + shift) <;> simpa [hsq] using hmul
  linarith

/-- **Weighted Divisor-Expectation Criterion for Binary Goldbach Pairs `(p, 2N - p)`**:
for any target `twoN ≥ 4`, prime set `S ⊆ [2, twoN - 2]`, and non-negative weight `w ≥ 0`,
if `∑_{p ∈ S} (4 - τ(2N - p)) w(2N - p) > ∑_{p ∈ S, IsSquare(2N - p)} w(2N - p)`,
then `twoN` admits a binary Goldbach representation `p + (twoN - p) = twoN` with `p ∈ S`. -/
theorem exists_goldbach_pair_of_weighted_divisor_lt_four
    [DecidablePred (IsSquare : ℕ → Prop)] {S : Finset ℕ} {twoN : ℕ}
    (hS : ∀ p ∈ S, Nat.Prime p ∧ p + 2 ≤ twoN)
    (w : ℕ → ℝ) (hw : ∀ m : ℕ, 0 ≤ w m)
    (hstrict :
      (∑ p ∈ S, if IsSquare (twoN - p) then w (twoN - p) else 0) <
        ∑ p ∈ S, (hyperbolaParityDetector (twoN - p) : ℝ) * w (twoN - p)) :
    ∃ p ∈ S, Nat.Prime p ∧ Nat.Prime (twoN - p) ∧ p + (twoN - p) = twoN := by
  by_contra hnone
  push Not at hnone
  have hle : ∑ p ∈ S, (hyperbolaParityDetector (twoN - p) : ℝ) * w (twoN - p) ≤
      ∑ p ∈ S, if IsSquare (twoN - p) then w (twoN - p) else 0 := by
    refine Finset.sum_le_sum (fun p hp => ?_)
    rcases hS p hp with ⟨hp_pr, hp_le⟩
    have hm2 : 2 ≤ twoN - p := by omega
    have hsum_eq : p + (twoN - p) = twoN := by omega
    have hnot_pr : ¬ Nat.Prime (twoN - p) := fun hq => hnone p hp hp_pr hq hsum_eq
    have hpt := hyperbolaParityDetector_le_two_prime_add_sq hm2
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot_pr), zero_add] at hpt
    have hpt_real : (hyperbolaParityDetector (twoN - p) : ℝ) ≤
        if IsSquare (twoN - p) then (1 : ℝ) else 0 := by
      by_cases hsq : IsSquare (twoN - p)
      · simp only [hsq, ↓reduceIte] at hpt ⊢
        exact_mod_cast hpt
      · simp only [hsq, ↓reduceIte] at hpt ⊢
        exact_mod_cast hpt
    have hmul := mul_le_mul_of_nonneg_right hpt_real (hw (twoN - p))
    by_cases hsq : IsSquare (twoN - p) <;> simpa [hsq] using hmul
  linarith

lemma liouvilleSign_prime {p : ℕ} (hp : Nat.Prime p) :
    liouvilleSign p = -1 := by
  simp [liouvilleSign, Nat.primeFactorsList_prime hp]

lemma one_add_liouvilleSign_nonneg (m : ℕ) :
    0 ≤ 1 + liouvilleSign m := by
  unfold liouvilleSign
  have hpow : ∀ k : ℕ, (-1 : ℤ) ^ k = 1 ∨ (-1 : ℤ) ^ k = -1 := by
    intro k
    induction k with
    | zero => left; rfl
    | succ k ih => rcases ih with h | h <;> simp [pow_succ, h]
  rcases hpow m.primeFactorsList.length with h | h <;> omega

/-- **Pointwise Bombieri Even-Parity Obstruction on `4 - τ(m)`**:
for every non-square integer `m ≥ 2`, `(4 - τ(m)) · (1 + λ(m)) ≤ 0` holds identically, proving
that on every non-square `m ≥ 2` and non-negative weight `w(m) ≥ 0`, any positive contribution of
`(4 - τ(m)) w(m)` is bounded above by the signed Liouville correlation `(τ(m) - 4) λ(m) w(m)`. -/
theorem pointwise_evenParity_hyperbola_obstruction {m : ℕ}
    (hm : 2 ≤ m) (hnotsq : ¬ IsSquare m) :
    hyperbolaParityDetector m * (1 + liouvilleSign m) ≤ 0 := by
  by_cases hp : Nat.Prime m
  · rw [liouvilleSign_prime hp]
    simp
  · have hge := divisorCount_ge_four_of_composite_not_sq hm hp hnotsq
    have hdet_nonpos : hyperbolaParityDetector m ≤ 0 := by
      unfold hyperbolaParityDetector; omega
    exact mul_nonpos_of_nonpos_of_nonneg hdet_nonpos (one_add_liouvilleSign_nonneg m)

/-- Weighted global form of the Bombieri even-parity obstruction on `4 - τ(m)`:
for any finite set `M` of non-square integers `≥ 2` and any non-negative weight `w : ℕ → ℝ`,
`∑_{m ∈ M} (4 - τ(m)) w(m) ≤ ∑_{m ∈ M} (τ(m) - 4) λ(m) w(m)`. -/
theorem weighted_evenParity_hyperbola_barrier {M : Finset ℕ}
    (hM : ∀ m ∈ M, 2 ≤ m ∧ ¬ IsSquare m) (w : ℕ → ℝ) (hw : ∀ m : ℕ, 0 ≤ w m) :
    (∑ m ∈ M, ((hyperbolaParityDetector m : ℤ) : ℝ) * w m) ≤
      ∑ m ∈ M, (-((hyperbolaParityDetector m : ℤ) : ℝ)) * (liouvilleSign m : ℝ) * w m := by
  refine Finset.sum_le_sum (fun m hm => ?_)
  rcases hM m hm with ⟨hm2, hnotsq⟩
  have hpt : ((hyperbolaParityDetector m * (1 + liouvilleSign m) : ℤ) : ℝ) ≤ 0 := by
    exact_mod_cast pointwise_evenParity_hyperbola_obstruction hm2 hnotsq
  push_cast at hpt
  have hmul := mul_nonpos_of_nonpos_of_nonneg hpt (hw m)
  linarith

/-! ## Part III: Rough-window pigeonhole and sub-unity Liouville bias equivalence for Goldbach -/

/-- Symmetric `z`-rough additive pair window
`S_z(2N) = {n ∈ [2, 2N - 2] : z < minFac n ∧ z < minFac (2N - n)}`. -/
def roughPairWindow (twoN z : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (twoN - 2)).filter (fun n => z < n.minFac ∧ z < (twoN - n).minFac)

/-- Count `C_z(2N)` of prime elements `p ∈ S_z(2N)`. -/
def roughPrimeCount (twoN z : ℕ) : ℕ :=
  ((roughPairWindow twoN z).filter Nat.Prime).card

/-- Subset of genuine binary Goldbach representations `(p, 2N - p)` inside `S_z(2N)`. -/
def goldbachRoughPairs (twoN z : ℕ) : Finset ℕ :=
  (roughPairWindow twoN z).filter (fun n => Nat.Prime n ∧ Nat.Prime (twoN - n))

lemma reflect_mem_roughPairWindow {twoN z n : ℕ} (hn : n ∈ roughPairWindow twoN z) :
    twoN - n ∈ roughPairWindow twoN z := by
  simp only [roughPairWindow, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
  rcases hn with ⟨⟨hlo, hhi⟩, hz1, hz2⟩
  have hrev : twoN - (twoN - n) = n := by omega
  refine ⟨⟨by omega, by omega⟩, hz2, ?_⟩
  rwa [hrev]

lemma card_reflectedPrimes_eq_roughPrimeCount (twoN z : ℕ) :
    ((roughPairWindow twoN z).filter (fun n => Nat.Prime (twoN - n))).card =
      roughPrimeCount twoN z := by
  symm
  unfold roughPrimeCount
  refine Finset.card_bij (fun n _ => twoN - n) ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    have hmem := hn.1
    simp only [roughPairWindow, Finset.mem_filter, Finset.mem_Icc] at hmem
    have hrev : twoN - (twoN - n) = n := by omega
    exact ⟨reflect_mem_roughPairWindow hn.1, hrev.symm ▸ hn.2⟩
  · intro a ha b hb heq
    simp only [Finset.mem_filter, roughPairWindow, Finset.mem_Icc] at ha hb
    omega
  · intro m hm
    simp only [Finset.mem_filter] at hm
    have hmem := hm.1
    simp only [roughPairWindow, Finset.mem_filter, Finset.mem_Icc] at hmem
    refine ⟨twoN - m, ?_, by omega⟩
    simp only [Finset.mem_filter]
    exact ⟨reflect_mem_roughPairWindow hm.1, hm.2⟩

/-- **Universal Rough-Window Pigeonhole Lower Bound for Binary Goldbach**:
for every target `twoN` and every roughness threshold `z`,
`2 · C_z(2N) ≤ |S_z(2N)| + |goldbachRoughPairs(2N, z)|`. -/
theorem roughWindow_pigeonhole_goldbach_lower_bound (twoN z : ℕ) :
    2 * roughPrimeCount twoN z ≤
      (roughPairWindow twoN z).card + (goldbachRoughPairs twoN z).card := by
  let A := (roughPairWindow twoN z).filter Nat.Prime
  let B := (roughPairWindow twoN z).filter (fun n => Nat.Prime (twoN - n))
  have hinter : A ∩ B = goldbachRoughPairs twoN z := by
    ext n
    simp only [A, B, goldbachRoughPairs, Finset.mem_inter, Finset.mem_filter]
    tauto
  have hunion_sub : A ∪ B ⊆ roughPairWindow twoN z :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hcard_ie := Finset.card_union_add_card_inter A B
  have hB : B.card = roughPrimeCount twoN z := card_reflectedPrimes_eq_roughPrimeCount twoN z
  have hA : A.card = roughPrimeCount twoN z := rfl
  have hle : (A ∪ B).card ≤ (roughPairWindow twoN z).card := Finset.card_le_card hunion_sub
  rw [hinter, hA, hB] at hcard_ie
  omega

/-- Whenever strictly more than half of the `z`-rough additive pair window `S_z(2N)` has `n` prime
(`|S_z(2N)| < 2 C_z(2N)`), `twoN` admits at least one binary Goldbach prime representation. -/
theorem exists_goldbach_of_roughPrimeCount_gt_half {twoN z : ℕ}
    (hgt : (roughPairWindow twoN z).card < 2 * roughPrimeCount twoN z) :
    ∃ p ∈ roughPairWindow twoN z, Nat.Prime p ∧ Nat.Prime (twoN - p) ∧ p + (twoN - p) = twoN := by
  have hpig := roughWindow_pigeonhole_goldbach_lower_bound twoN z
  have hpos : 0 < (goldbachRoughPairs twoN z).card := by omega
  rcases Finset.card_pos.mp hpos with ⟨p, hp⟩
  simp only [goldbachRoughPairs, Finset.mem_filter] at hp
  have hmem := hp.1
  simp only [roughPairWindow, Finset.mem_filter, Finset.mem_Icc] at hmem
  exact ⟨p, hp.1, hp.2.1, hp.2.2, by omega⟩

/-- Every integer `m ≥ 2` satisfying `z < minFac m` and `m < (z + 1) ^ 3` has either `1` prime
factor (prime, `λ(m) = -1`) or `2` prime factors (semiprime, `λ(m) = +1`). -/
lemma liouvilleSign_of_rough_lt_cube {m z : ℕ}
    (hm2 : 2 ≤ m) (hrough : z < m.minFac) (hlt : m < (z + 1) ^ 3) :
    (Nat.Prime m ∧ liouvilleSign m = -1) ∨ (¬ Nat.Prime m ∧ liouvilleSign m = 1) := by
  by_cases hp : Nat.Prime m
  · exact Or.inl ⟨hp, liouvilleSign_prime hp⟩
  · right
    refine ⟨hp, ?_⟩
    -- Every prime in `m.primeFactorsList` is `≥ m.minFac ≥ z + 1`.
    have hprod : m.primeFactorsList.prod = m := Nat.prod_primeFactorsList (by omega)
    have hall_ge : ∀ q ∈ m.primeFactorsList, z + 1 ≤ q := by
      intro q hq
      have hqp := Nat.prime_of_mem_primeFactorsList hq
      have hqdvd := Nat.dvd_of_mem_primeFactorsList hq
      have hmin : m.minFac ≤ q := Nat.minFac_le_of_dvd hqp.two_le hqdvd
      omega
    have hlen_lt3 : m.primeFactorsList.length < 3 := by
      by_contra hge3
      push Not at hge3
      have hlist : ∀ (L : List ℕ), (∀ q ∈ L, z + 1 ≤ q) → (z + 1) ^ L.length ≤ L.prod := by
        intro L
        induction L with
        | nil => simp
        | cons a tl ih =>
          intro hL
          simp only [List.length_cons, List.prod_cons, pow_succ']
          exact Nat.mul_le_mul (hL a List.mem_cons_self)
            (ih (fun q hq => hL q (List.mem_cons_of_mem _ hq)))
      have hpow_le : (z + 1) ^ m.primeFactorsList.length ≤ m.primeFactorsList.prod :=
        hlist m.primeFactorsList hall_ge
      have h3_le : (z + 1) ^ 3 ≤ (z + 1) ^ m.primeFactorsList.length :=
        Nat.pow_le_pow_right (by omega) hge3
      rw [hprod] at hpow_le
      omega
    have hlen_gt1 : 1 < m.primeFactorsList.length := by
      rcases m_list : m.primeFactorsList with _ | ⟨q, rest⟩
      · rw [m_list, List.prod_nil] at hprod; omega
      · rcases rest with _ | ⟨q₂, rest₂⟩
        · have hqp : Nat.Prime q :=
            Nat.prime_of_mem_primeFactorsList (by rw [m_list]; simp)
          rw [m_list, List.prod_singleton] at hprod
          exact (hp (hprod ▸ hqp)).elim
        · simp
    have hlen_eq2 : m.primeFactorsList.length = 2 := by omega
    simp [liouvilleSign, hlen_eq2]

/-- **Exact Three-Class Reflection and Binary Chowla Identity on `S_z(2N)` for `2N ≤ (z + 1)^3`**:
whenever `twoN ≤ (z + 1) ^ 3`, every `n ∈ S_z(2N)` has `Ω(n), Ω(2N - n) ∈ {1, 2}`, giving exact
linear relations connecting `|S_z(2N)|`, `C_z(2N)`, `|goldbachRoughPairs|`, and the binary
Liouville correlation `∑_{n ∈ S_z(2N)} λ(n) λ(2N - n)`. -/
theorem roughWindow_threeClass_and_chowla_identity {twoN z : ℕ}
    (hcube : twoN ≤ (z + 1) ^ 3) :
    let S := roughPairWindow twoN z
    let N_pp := (goldbachRoughPairs twoN z).card
    let N_ps := (S.filter (fun n => Nat.Prime n ∧ ¬ Nat.Prime (twoN - n))).card
    let N_ss := (S.filter (fun n => ¬ Nat.Prime n ∧ ¬ Nat.Prime (twoN - n))).card
    roughPrimeCount twoN z = N_pp + N_ps ∧
      S.card = N_pp + 2 * N_ps + N_ss ∧
      (∑ n ∈ S, liouvilleSign n * liouvilleSign (twoN - n)) =
        (N_pp : ℤ) - 2 * (N_ps : ℤ) + (N_ss : ℤ) := by
  intro S N_pp N_ps N_ss
  let F_pp := goldbachRoughPairs twoN z
  let F_ps := S.filter (fun n => Nat.Prime n ∧ ¬ Nat.Prime (twoN - n))
  let F_sp := S.filter (fun n => ¬ Nat.Prime n ∧ Nat.Prime (twoN - n))
  let F_ss := S.filter (fun n => ¬ Nat.Prime n ∧ ¬ Nat.Prime (twoN - n))
  have hsp_card : F_sp.card = N_ps := by
    dsimp [F_sp, N_ps]
    refine Finset.card_bij (fun n _ => twoN - n) ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter] at hn ⊢
      have hmem := hn.1
      simp only [S, roughPairWindow, Finset.mem_filter, Finset.mem_Icc] at hmem
      have hrev : twoN - (twoN - n) = n := by omega
      exact ⟨reflect_mem_roughPairWindow hn.1, hn.2.2, hrev.symm ▸ hn.2.1⟩
    · intro a ha b hb heq
      simp only [Finset.mem_filter, S, roughPairWindow, Finset.mem_Icc] at ha hb
      omega
    · intro m hm
      simp only [Finset.mem_filter] at hm
      have hmem := hm.1
      simp only [S, roughPairWindow, Finset.mem_filter, Finset.mem_Icc] at hmem
      refine ⟨twoN - m, ?_, by omega⟩
      simp only [Finset.mem_filter]
      have hrev : twoN - (twoN - m) = m := by omega
      exact ⟨reflect_mem_roughPairWindow hm.1, hm.2.2, hrev.symm ▸ hm.2.1⟩
  have h1 : roughPrimeCount twoN z = N_pp + N_ps := by
    have hu : S.filter Nat.Prime = F_pp ∪ F_ps := by
      ext n
      simp only [F_pp, F_ps, goldbachRoughPairs, S, Finset.mem_union, Finset.mem_filter]
      by_cases hq : Nat.Prime (twoN - n) <;> tauto
    have hd : Disjoint F_pp F_ps :=
      Finset.disjoint_filter.mpr (fun _ _ hA hB => hB.2 hA.2)
    unfold roughPrimeCount
    change (S.filter Nat.Prime).card = N_pp + N_ps
    rw [hu, Finset.card_union_of_disjoint hd]
  have hd_ps_sp : Disjoint (F_pp ∪ F_ps) F_sp := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_filter.mpr (fun _ _ hA hB => hB.1 hA.1),
           Finset.disjoint_filter.mpr (fun _ _ hA hB => hB.1 hA.1)⟩
  have hd_all_ss : Disjoint ((F_pp ∪ F_ps) ∪ F_sp) F_ss := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
    exact ⟨⟨Finset.disjoint_filter.mpr (fun _ _ hA hB => hB.1 hA.1),
            Finset.disjoint_filter.mpr (fun _ _ hA hB => hB.1 hA.1)⟩,
           Finset.disjoint_filter.mpr (fun _ _ hA hB => hB.2 hA.2)⟩
  have hd_pp_ps : Disjoint F_pp F_ps :=
    Finset.disjoint_filter.mpr (fun _ _ hA hB => hB.2 hA.2)
  have hS_eq : S = ((F_pp ∪ F_ps) ∪ F_sp) ∪ F_ss := by
    ext n
    simp only [F_pp, F_ps, F_sp, F_ss, goldbachRoughPairs, S, Finset.mem_union, Finset.mem_filter]
    by_cases hp : Nat.Prime n <;> by_cases hq : Nat.Prime (twoN - n) <;> tauto
  have h2 : S.card = N_pp + 2 * N_ps + N_ss := by
    conv_lhs => rw [hS_eq]
    rw [Finset.card_union_of_disjoint hd_all_ss, Finset.card_union_of_disjoint hd_ps_sp,
      Finset.card_union_of_disjoint hd_pp_ps, hsp_card]
    dsimp [F_pp, F_ps, F_ss, N_pp, N_ps, N_ss]
    omega
  refine ⟨h1, h2, ?_⟩
  -- Evaluate `liouvilleSign n * liouvilleSign (twoN - n)` on each of the four disjoint pieces.
  have hval : ∀ n ∈ S,
      liouvilleSign n * liouvilleSign (twoN - n) =
        if Nat.Prime n ∧ Nat.Prime (twoN - n) then 1
        else if ¬ Nat.Prime n ∧ ¬ Nat.Prime (twoN - n) then 1
        else -1 := by
    intro n hn
    have hmem := hn
    simp only [S, roughPairWindow, Finset.mem_filter, Finset.mem_Icc] at hmem
    rcases hmem with ⟨⟨hlo, hhi⟩, hz1, hz2⟩
    have hlt1 : n < (z + 1) ^ 3 := by omega
    have hlt2 : twoN - n < (z + 1) ^ 3 := by omega
    have hL1 := liouvilleSign_of_rough_lt_cube hlo hz1 hlt1
    have hL2 := liouvilleSign_of_rough_lt_cube (by omega) hz2 hlt2
    rcases hL1 with ⟨hp, hsn⟩ | ⟨hnp, hsn⟩
    · rcases hL2 with ⟨hq, hsm⟩ | ⟨hnq, hsm⟩
      · simp [hp, hq, hsn, hsm]
      · simp [hp, hnq, hsn, hsm]
    · rcases hL2 with ⟨hq, hsm⟩ | ⟨hnq, hsm⟩
      · simp [hnp, hq, hsn, hsm]
      · simp [hnp, hnq, hsn, hsm]
  conv_lhs => rw [hS_eq]
  rw [Finset.sum_union hd_all_ss, Finset.sum_union hd_ps_sp, Finset.sum_union hd_pp_ps]
  have hs_pp : ∑ n ∈ F_pp, liouvilleSign n * liouvilleSign (twoN - n) = (N_pp : ℤ) := by
    have : ∀ n ∈ F_pp, liouvilleSign n * liouvilleSign (twoN - n) = 1 := by
      intro n hn
      simp only [F_pp, goldbachRoughPairs, Finset.mem_filter] at hn
      rw [hval n hn.1, ite_eq_left_of_eq_true _ _ (eq_true hn.2)]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hs_ps : ∑ n ∈ F_ps, liouvilleSign n * liouvilleSign (twoN - n) = -(N_ps : ℤ) := by
    have : ∀ n ∈ F_ps, liouvilleSign n * liouvilleSign (twoN - n) = -1 := by
      intro n hn
      simp only [F_ps, Finset.mem_filter] at hn
      have hnot1 : ¬ (Nat.Prime n ∧ Nat.Prime (twoN - n)) := fun h => hn.2.2 h.2
      have hnot2 : ¬ (¬ Nat.Prime n ∧ ¬ Nat.Prime (twoN - n)) := fun h => h.1 hn.2.1
      rw [hval n hn.1, ite_eq_right_of_eq_false _ _ (eq_false hnot1),
        ite_eq_right_of_eq_false _ _ (eq_false hnot2)]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]; ring
  have hs_sp : ∑ n ∈ F_sp, liouvilleSign n * liouvilleSign (twoN - n) = -(N_ps : ℤ) := by
    have : ∀ n ∈ F_sp, liouvilleSign n * liouvilleSign (twoN - n) = -1 := by
      intro n hn
      simp only [F_sp, Finset.mem_filter] at hn
      have hnot1 : ¬ (Nat.Prime n ∧ Nat.Prime (twoN - n)) := fun h => hn.2.1 h.1
      have hnot2 : ¬ (¬ Nat.Prime n ∧ ¬ Nat.Prime (twoN - n)) := fun h => h.2 hn.2.2
      rw [hval n hn.1, ite_eq_right_of_eq_false _ _ (eq_false hnot1),
        ite_eq_right_of_eq_false _ _ (eq_false hnot2)]
    rw [Finset.sum_congr rfl this, Finset.sum_const, hsp_card, nsmul_eq_mul]; ring
  have hs_ss : ∑ n ∈ F_ss, liouvilleSign n * liouvilleSign (twoN - n) = (N_ss : ℤ) := by
    have : ∀ n ∈ F_ss, liouvilleSign n * liouvilleSign (twoN - n) = 1 := by
      intro n hn
      simp only [F_ss, Finset.mem_filter] at hn
      have hnot1 : ¬ (Nat.Prime n ∧ Nat.Prime (twoN - n)) := fun h => hn.2.1 h.1
      rw [hval n hn.1, ite_eq_right_of_eq_false _ _ (eq_false hnot1),
        ite_eq_left_of_eq_true _ _ (eq_true hn.2)]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hs_pp, hs_ps, hs_sp, hs_ss]
  ring

/-- **Exact Non-Weakening Sub-Unity Liouville Bias Equivalence for Binary Goldbach**:
whenever `twoN ≤ (z + 1) ^ 3` and `C_z(2N) > 0`, `twoN` admits a binary Goldbach prime pair in
`S_z(2N)` **if and only if** the conditional Liouville sum on `z`-rough primes is strictly below
complete `+1` alignment: `∑_{p ∈ S_z(2N) prime} λ(2N - p) < C_z(2N)`. -/
theorem goldbach_roughWindow_iff_subUnity_liouville_bias {twoN z : ℕ}
    (hcube : twoN ≤ (z + 1) ^ 3) :
    (goldbachRoughPairs twoN z).Nonempty ↔
      (∑ p ∈ (roughPairWindow twoN z).filter Nat.Prime, liouvilleSign (twoN - p)) <
        (roughPrimeCount twoN z : ℤ) := by
  let P_set := (roughPairWindow twoN z).filter Nat.Prime
  let F_pp := goldbachRoughPairs twoN z
  let F_ps := (roughPairWindow twoN z).filter (fun n => Nat.Prime n ∧ ¬ Nat.Prime (twoN - n))
  have hu : P_set = F_pp ∪ F_ps := by
    ext n
    simp only [P_set, F_pp, F_ps, goldbachRoughPairs, Finset.mem_union, Finset.mem_filter]
    by_cases hq : Nat.Prime (twoN - n) <;> tauto
  have hd : Disjoint F_pp F_ps :=
    Finset.disjoint_filter.mpr (fun _ _ hA hB => hB.2 hA.2)
  have hcard : roughPrimeCount twoN z = F_pp.card + F_ps.card := by
    unfold roughPrimeCount
    change P_set.card = _
    rw [hu, Finset.card_union_of_disjoint hd]
  have hsum : ∑ p ∈ P_set, liouvilleSign (twoN - p) = (F_ps.card : ℤ) - (F_pp.card : ℤ) := by
    rw [hu, Finset.sum_union hd]
    have h1 : ∀ p ∈ F_pp, liouvilleSign (twoN - p) = -1 := by
      intro p hp
      simp only [F_pp, goldbachRoughPairs, Finset.mem_filter] at hp
      exact liouvilleSign_prime hp.2.2
    have h2 : ∀ p ∈ F_ps, liouvilleSign (twoN - p) = 1 := by
      intro p hp
      simp only [F_ps, roughPairWindow, Finset.mem_filter, Finset.mem_Icc] at hp
      have hL := liouvilleSign_of_rough_lt_cube (m := twoN - p) (z := z)
        (by omega) hp.1.2.2 (by omega)
      rcases hL with ⟨hq, _⟩ | ⟨_, hs⟩
      · exact (hp.2.2 hq).elim
      · exact hs
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul]
    ring
  rw [← Finset.card_pos]
  have hiff : 0 < F_pp.card ↔
      (F_ps.card : ℤ) - (F_pp.card : ℤ) < ((F_pp.card + F_ps.card : ℕ) : ℤ) := by
    push_cast; omega
  rw [hiff, ← hcard]
  exact Iff.of_eq (congrArg (· < (roughPrimeCount twoN z : ℤ)) hsum.symm)

end TruthMines.TwinPrimeActiveTubeBounds

