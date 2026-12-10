import TruthMines.SmoothCoveringSystems.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.NormNum

/-!
# Non-Chordal Cluster Bonferroni Bounds and Chordal / Three-Modulus Formalizations

In `arXiv:2605.18644v1` (May 18, 2026, Section 2), Open Problem 4 of Harrington, Klein, Lowrance,
and Trifonov asks for less restrictive sufficient conditions under which Theorem 1.9's three-term
coprime inclusion-exclusion bound `coveredDensity S ≤ coprimeBonferroniBound S` holds without
`L = 2^a * 3^b * 5^c`, noting directly after Open Problem 4 that `|S| = 3` suffices. Subsequently,
Filip Majchrzak (`doi:10.5281/zenodo.24408596`, November 21, 2026, Section 4) proved that Theorem
1.9 holds whenever the coprime graph of `S` is **chordal** (contains no induced cycle of length
`≥ 4`), which includes the split-graph case of an internally non-coprime hub joined to a
pairwise-coprime clique.

This module establishes:

1. **Non-Chordal Complete-Multipartite Cluster Bounds (`coveredDensity_le_bonferroni_of_pointwise_single_heavy_clusters`,
   `exists_two_heavy_clusters_of_bonferroni_failure`, `coveredDensity_le_bonferroni_of_single_heavy_clusters`,
   `coveredDensity_le_bonferroni_of_three_clusters`, `nonchordal_single_heavy_cluster_bonferroni`)**:
   for any partition `S = C₀ ⊔ C₁ ⊔ ⋯ ⊔ C_k` into arbitrarily many cross-coprime clusters where
   each `C_i` is internally pairwise non-coprime (`gcd(m, m') > 1`), if `S₁(C_i) ≤ 1` pointwise for
   every `1 ≤ i ≤ k` while `S₁(C₀)` is **completely unrestricted**, then
   `coveredDensity S ≤ coprimeBonferroniBound S` (subsuming both the three-cluster theorem and the
   `ℓ²` condition `∑_{i=1}^k S₁(C_i)^2 ≤ 1`). Consequently (`exists_two_heavy_clusters_of_bonferroni_failure`),
   any failure `coprimeBonferroniBound S < coveredDensity S` on a complete multipartite coprime
   graph requires **at least two** clusters in the partition to have reciprocal sum strictly greater
   than `1`. Whenever `|C₀| ≥ 2` and `|C₁| ≥ 2` (for instance, an even heavy cluster `C₀` joined to
   multi-element odd-prime-power clusters `{p_i, p_i^2, ...}`), the coprime graph contains induced
   `4`-cycles (`HasInducedCoprimeFourCycle S`) and is therefore **strictly non-chordal** (outside
   Majchrzak's §4 chordal theorem).
2. **Independent Formalizations of Known Special Cases (`coveredDensity_le_bonferroni_of_card_le_three`,
   `coveredDensity_le_bonferroni_of_hub_plus_coprime_tail`)**:
   gives self-contained Lean 4 proofs of Harrington–Klein–Lowrance–Trifonov's `|S| ≤ 3` observation
   and of the chordal split-graph hub-plus-coprime-tail corollary (deduced via `∑_{n ≥ 2} 1/n^2 ≤ 1`).
-/

set_option autoImplicit false

namespace TruthMines.SmoothCoveringSystems

/-! ## General Density Subadditivity and Unrestricted `|S| ≤ 3` Theorem -/

theorem coveredDensity_union_le {S₁ S₂ : Finset Congruence}
    (h₁ : ValidModuli S₁) (h₂ : ValidModuli S₂) :
    coveredDensity (S₁ ∪ S₂) ≤ coveredDensity S₁ + coveredDensity S₂ := by
  have hU : ValidModuli (S₁ ∪ S₂) := h₁.union h₂
  set L := systemLcm (S₁ ∪ S₂)
  have hL : 0 < L := systemLcm_pos hU
  have hdivU : ModuliDivide (S₁ ∪ S₂) L := moduliDivide_systemLcm (S₁ ∪ S₂)
  have hdiv₁ : ModuliDivide S₁ L := fun c hc => hdivU c (Finset.mem_union_left _ hc)
  have hdiv₂ : ModuliDivide S₂ L := fun c hc => hdivU c (Finset.mem_union_right _ hc)
  rw [← coveredDensity_eq_of_moduliDivide hU hdivU hL,
    ← coveredDensity_eq_of_moduliDivide h₁ hdiv₁ hL,
    ← coveredDensity_eq_of_moduliDivide h₂ hdiv₂ hL, ← add_div]
  have hLq : (0 : ℚ) < (L : ℚ) := Nat.cast_pos.mpr hL
  exact div_le_div_of_nonneg_right (by exact_mod_cast coveredCount_union_le L S₁ S₂) (le_of_lt hLq)

theorem coprimePairSum_empty : coprimePairSum ∅ = 0 := by
  unfold coprimePairSum coprimeCliqueSum
  rw [Finset.powersetCard_eq_empty.mpr (by simp)]
  simp

theorem coprimeTripleSum_empty : coprimeTripleSum ∅ = 0 := by
  unfold coprimeTripleSum coprimeCliqueSum
  rw [Finset.powersetCard_eq_empty.mpr (by simp)]
  simp

theorem coprimeBonferroniBound_empty : coprimeBonferroniBound ∅ = 0 := by
  unfold coprimeBonferroniBound reciprocalSum
  rw [coprimePairSum_empty, coprimeTripleSum_empty]
  simp

theorem no_coprime_singleton (c : Congruence) :
    ∀ a ∈ ({c} : Finset Congruence), ∀ b ∈ ({c} : Finset Congruence),
      a ≠ b → ¬ Nat.Coprime a.modulus b.modulus := by
  intro a ha b hb hne
  rw [Finset.mem_singleton] at ha hb
  exact False.elim (hne (ha.trans hb.symm))

theorem coprimeBonferroniBound_singleton (c : Congruence) :
    coprimeBonferroniBound {c} = (1 : ℚ) / (c.modulus : ℚ) := by
  have hno : ∀ a ∈ ({c} : Finset Congruence), ∀ b ∈ ({c} : Finset Congruence),
      a ≠ b → ¬ Nat.Coprime a.modulus b.modulus := by
    intro a ha b hb hne
    rw [Finset.mem_singleton] at ha hb
    exact False.elim (hne (ha.trans hb.symm))
  have hp : coprimePairSum {c} = 0 := coprimeCliqueSum_eq_zero_of_no_coprime (by omega) hno
  have ht : coprimeTripleSum {c} = 0 := coprimeCliqueSum_eq_zero_of_no_coprime (by omega) hno
  unfold coprimeBonferroniBound reciprocalSum
  rw [hp, ht, Finset.sum_singleton]
  ring

theorem coveredDensity_le_bonferroni_pair {c₁ c₂ : Congruence}
    (hS : ValidModuli {c₁, c₂}) (hne : c₁ ≠ c₂) :
    coveredDensity {c₁, c₂} ≤ coprimeBonferroniBound {c₁, c₂} := by
  have hc₁ : 2 ≤ c₁.modulus := hS c₁ (by simp)
  have hc₂ : 2 ≤ c₂.modulus := hS c₂ (by simp)
  have hv₁ : ValidModuli {c₁} := fun x hx => by rw [Finset.mem_singleton.mp hx]; exact hc₁
  have hv₂ : ValidModuli {c₂} := fun x hx => by rw [Finset.mem_singleton.mp hx]; exact hc₂
  by_cases hcop : Nat.Coprime c₁.modulus c₂.modulus
  · have hu : ({c₁, c₂} : Finset Congruence) = {c₁} ∪ {c₂} := by ext x; simp
    have hdisj : Disjoint ({c₁} : Finset Congruence) {c₂} := by simp [hne]
    have hcross : ∀ a ∈ ({c₁} : Finset Congruence), ∀ b ∈ ({c₂} : Finset Congruence),
        Nat.Coprime a.modulus b.modulus := by
      intro a ha b hb
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
      exact hcop
    have hdens := one_sub_coveredDensity_union hv₁ hv₂ hcross
    have hbonf := coprimeBonferroniBound_union_of_coprime hdisj hcross
    rw [ ← hu ] at hdens hbonf
    rw [coveredDensity_singleton c₁ hc₁, coveredDensity_singleton c₂ hc₂] at hdens
    have hp1 : coprimePairSum {c₁} = 0 :=
      coprimeCliqueSum_eq_zero_of_no_coprime (by omega) (no_coprime_singleton _)
    have hp2 : coprimePairSum {c₂} = 0 :=
      coprimeCliqueSum_eq_zero_of_no_coprime (by omega) (no_coprime_singleton _)
    have ht1 : coprimeTripleSum {c₁} = 0 :=
      coprimeCliqueSum_eq_zero_of_no_coprime (by omega) (no_coprime_singleton _)
    have ht2 : coprimeTripleSum {c₂} = 0 :=
      coprimeCliqueSum_eq_zero_of_no_coprime (by omega) (no_coprime_singleton _)
    unfold reciprocalSum at hbonf
    rw [Finset.sum_singleton, Finset.sum_singleton, hp1, hp2, ht1, ht2] at hbonf
    linarith
  · have hno : ∀ a ∈ ({c₁, c₂} : Finset Congruence), ∀ b ∈ ({c₁, c₂} : Finset Congruence),
        a ≠ b → ¬ Nat.Coprime a.modulus b.modulus := by
      intro a ha b hb hab hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact hab rfl
      · exact hcop hc
      · exact hcop hc.symm
      · exact hab rfl
    have hp : coprimePairSum {c₁, c₂} = 0 :=
      coprimeCliqueSum_eq_zero_of_no_coprime (by omega) hno
    have ht : coprimeTripleSum {c₁, c₂} = 0 :=
      coprimeCliqueSum_eq_zero_of_no_coprime (by omega) hno
    unfold coprimeBonferroniBound
    rw [hp, ht]
    linarith [coveredDensity_le_reciprocalSum hS]

theorem coprimeTripleSum_eq_zero_of_card_lt_three {S : Finset Congruence} (h : S.card < 3) :
    coprimeTripleSum S = 0 := by
  unfold coprimeTripleSum coprimeCliqueSum
  rw [Finset.powersetCard_eq_empty.mpr h]
  simp

/-- Adding a congruence `d` coprime to no element of `R` (with `R.card ≤ 2`) adds `1 / d.modulus`
to `coprimeBonferroniBound`. -/
theorem triple_of_isolated_vertex {d : Congruence} {R : Finset Congruence}
    (hdR : d ∉ R) (hRcard : R.card = 2)
    (hval : ValidModuli (insert d R))
    (hR : coveredDensity R ≤ coprimeBonferroniBound R)
    (hiso : ∀ r ∈ R, ¬ Nat.Coprime r.modulus d.modulus) :
    coveredDensity (insert d R) ≤ coprimeBonferroniBound (insert d R) := by
  have hd : 2 ≤ d.modulus := hval d (Finset.mem_insert_self d R)
  have hvR : ValidModuli R := fun x hx => hval x (Finset.mem_insert_of_mem hx)
  have hvd : ValidModuli {d} := fun x hx => by rw [Finset.mem_singleton.mp hx]; exact hd
  have hpair : coprimePairSum (insert d R) = coprimePairSum R := by
    unfold coprimePairSum coprimeCliqueSum
    have hfilt : ((insert d R).powersetCard 2).filter IsPairwiseCoprimeModuli =
        (R.powersetCard 2).filter IsPairwiseCoprimeModuli := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨hsub, hcard⟩, hcop⟩
        refine ⟨⟨?_, hcard⟩, hcop⟩
        intro x hx
        rcases Finset.mem_insert.mp (hsub hx) with rfl | hxR
        · exfalso
          rcases Finset.card_eq_two.mp hcard with ⟨u, v, huv, hTuv⟩
          rw [hTuv] at hx
          rcases Finset.mem_insert.mp hx with hdu | hdv
          · subst hdu
            have hvT : v ∈ T := by rw [hTuv]; simp
            rcases Finset.mem_insert.mp (hsub hvT) with rfl | hvR'
            · exact huv rfl
            · exact hiso v hvR' (hcop v hvT x (by rw [hTuv]; simp) huv.symm)
          · rw [Finset.mem_singleton] at hdv
            subst hdv
            have huT : u ∈ T := by rw [hTuv]; simp
            rcases Finset.mem_insert.mp (hsub huT) with rfl | huR'
            · exact huv rfl
            · exact hiso u huR' (hcop u huT x (by rw [hTuv]; simp) huv)
        · exact hxR
      · rintro ⟨⟨hsub, hcard⟩, hcop⟩
        exact ⟨⟨Finset.Subset.trans hsub (Finset.subset_insert d R), hcard⟩, hcop⟩
    rw [hfilt]
  have htri : coprimeTripleSum (insert d R) = 0 := by
    unfold coprimeTripleSum coprimeCliqueSum
    have hempty : ((insert d R).powersetCard 3).filter IsPairwiseCoprimeModuli = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro T hT hcop
      rw [Finset.mem_powersetCard] at hT
      have hcardI : (insert d R).card = 3 := by rw [Finset.card_insert_of_notMem hdR, hRcard]
      have hTeq : T = insert d R := Finset.eq_of_subset_of_card_le hT.1 (by omega)
      rcases Finset.card_eq_two.mp hRcard with ⟨u, _, _, hRuv⟩
      have huR : u ∈ R := by rw [hRuv]; simp
      have huT : u ∈ T := by rw [hTeq]; exact Finset.mem_insert_of_mem huR
      have hdT : d ∈ T := by rw [hTeq]; exact Finset.mem_insert_self d R
      have hud : u ≠ d := fun h => hdR (h ▸ huR)
      exact hiso u huR (hcop u huT d hdT hud)
    rw [hempty, Finset.sum_empty]
  have htriR : coprimeTripleSum R = 0 := coprimeTripleSum_eq_zero_of_card_lt_three (by omega)
  have hu : insert d R = {d} ∪ R := by ext x; simp
  have hdens : coveredDensity (insert d R) ≤ (1 : ℚ) / (d.modulus : ℚ) + coveredDensity R := by
    rw [hu]
    have hle := coveredDensity_union_le hvd hvR
    rwa [coveredDensity_singleton d hd] at hle
  unfold coprimeBonferroniBound at hR ⊢
  rw [htriR] at hR
  rw [hpair, htri]
  unfold reciprocalSum
  rw [Finset.sum_insert hdR]
  change coveredDensity (insert d R) ≤
    ((1 : ℚ) / (d.modulus : ℚ) + reciprocalSum R) - coprimePairSum R + 0
  linarith

/-- Adding a congruence `a` coprime to every element of `R` (with `R.card = 2`) preserves
`coveredDensity ≤ coprimeBonferroniBound`. -/
theorem triple_of_dominating_vertex {a : Congruence} {R : Finset Congruence}
    (haR : a ∉ R) (hRcard : R.card = 2)
    (hval : ValidModuli (insert a R))
    (hR : coveredDensity R ≤ coprimeBonferroniBound R)
    (hdom : ∀ r ∈ R, Nat.Coprime a.modulus r.modulus) :
    coveredDensity (insert a R) ≤ coprimeBonferroniBound (insert a R) := by
  have ha : 2 ≤ a.modulus := hval a (Finset.mem_insert_self a R)
  have hvR : ValidModuli R := fun x hx => hval x (Finset.mem_insert_of_mem hx)
  have hva : ValidModuli {a} := fun x hx => by rw [Finset.mem_singleton.mp hx]; exact ha
  have hu : insert a R = {a} ∪ R := by ext x; simp
  have hdisj : Disjoint ({a} : Finset Congruence) R := by simp [haR]
  have hcross : ∀ x ∈ ({a} : Finset Congruence), ∀ r ∈ R, Nat.Coprime x.modulus r.modulus := by
    intro x hx r hr
    rw [Finset.mem_singleton.mp hx]
    exact hdom r hr
  have hdens := one_sub_coveredDensity_union hva hvR hcross
  rw [← hu, coveredDensity_singleton a ha] at hdens
  have hbonf := coprimeBonferroniBound_union_of_coprime hdisj hcross
  rw [← hu] at hbonf
  have hpa : coprimePairSum {a} = 0 :=
    coprimeCliqueSum_eq_zero_of_no_coprime (by omega) (no_coprime_singleton _)
  have hta : coprimeTripleSum {a} = 0 := coprimeTripleSum_eq_zero_of_card_lt_three (by simp)
  have htR : coprimeTripleSum R = 0 := coprimeTripleSum_eq_zero_of_card_lt_three (by omega)
  have hra : reciprocalSum {a} = (1 : ℚ) / (a.modulus : ℚ) := by
    unfold reciprocalSum; simp
  rw [hra, hpa, hta, htR] at hbonf
  have h1sub : (0 : ℚ) ≤ 1 - (1 : ℚ) / (a.modulus : ℚ) := by
    have hge : (2 : ℚ) ≤ (a.modulus : ℚ) := by exact_mod_cast ha
    have hle1 : (1 : ℚ) / (a.modulus : ℚ) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    linarith
  have hmul : (1 - (1 : ℚ) / (a.modulus : ℚ)) * coveredDensity R ≤
      (1 - (1 : ℚ) / (a.modulus : ℚ)) * coprimeBonferroniBound R :=
    mul_le_mul_of_nonneg_left hR h1sub
  unfold coprimeBonferroniBound at hmul
  rw [htR] at hmul
  linarith

/-- **Unrestricted Three-Modulus Theorem (`arXiv:2605.18644`, Section 2, Open Problem 4)**:
for any finite congruence system `S` with valid moduli `≥ 2` and `S.card ≤ 3` (with no
restriction on the prime divisors of `systemLcm S`), `coveredDensity S ≤ coprimeBonferroniBound S`. -/
theorem coveredDensity_le_bonferroni_of_card_le_three {S : Finset Congruence}
    (hS : ValidModuli S) (hcard : S.card ≤ 3) :
    coveredDensity S ≤ coprimeBonferroniBound S := by
  have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · rw [Finset.card_eq_zero.mp h0, coprimeBonferroniBound_empty]
    simp [coveredDensity, coveredCount, coveredSet, systemLcm]
  · rcases Finset.card_eq_one.mp h1 with ⟨c, rfl⟩
    rw [coveredDensity_singleton c (hS c (by simp)), coprimeBonferroniBound_singleton]
  · rcases Finset.card_eq_two.mp h2 with ⟨c₁, c₂, hne, rfl⟩
    exact coveredDensity_le_bonferroni_pair hS hne
  · rcases Finset.card_eq_three.mp h3 with ⟨c₁, c₂, c₃, h12, h13, h23, rfl⟩
    by_cases b12 : Nat.Coprime c₁.modulus c₂.modulus <;>
      by_cases b13 : Nat.Coprime c₁.modulus c₃.modulus <;>
      by_cases b23 : Nat.Coprime c₂.modulus c₃.modulus
    · -- 3 edges: c₁ dominates {c₂, c₃}
      exact triple_of_dominating_vertex (by simp [h12, h13]) (Finset.card_pair h23) hS
        (coveredDensity_le_bonferroni_pair (fun x hx => hS x (Finset.mem_insert_of_mem hx)) h23)
        (fun r hr => by
          rcases Finset.mem_insert.mp hr with rfl | hr'
          · exact b12
          · rw [Finset.mem_singleton.mp hr']; exact b13)
    · -- edges (1,2), (1,3): c₁ dominates {c₂, c₃}
      exact triple_of_dominating_vertex (by simp [h12, h13]) (Finset.card_pair h23) hS
        (coveredDensity_le_bonferroni_pair (fun x hx => hS x (Finset.mem_insert_of_mem hx)) h23)
        (fun r hr => by
          rcases Finset.mem_insert.mp hr with rfl | hr'
          · exact b12
          · rw [Finset.mem_singleton.mp hr']; exact b13)
    · -- edges (1,2), (2,3): c₂ dominates {c₁, c₃}
      have hswap : ({c₁, c₂, c₃} : Finset Congruence) = insert c₂ {c₁, c₃} := by
        ext x; simp [or_left_comm]
      rw [hswap]
      exact triple_of_dominating_vertex (by simp [Ne.symm h12, h23]) (Finset.card_pair h13)
        (hswap ▸ hS)
        (coveredDensity_le_bonferroni_pair (fun x hx => (hswap ▸ hS) x (Finset.mem_insert_of_mem hx)) h13)
        (fun r hr => by
          rcases Finset.mem_insert.mp hr with rfl | hr'
          · exact b12.symm
          · rw [Finset.mem_singleton.mp hr']; exact b23)
    · -- single edge (1,2): c₃ is isolated from {c₁, c₂}
      have hswap : ({c₁, c₂, c₃} : Finset Congruence) = insert c₃ {c₁, c₂} := by
        ext x; simp [or_comm, or_left_comm]
      rw [hswap]
      exact triple_of_isolated_vertex (by simp [Ne.symm h13, Ne.symm h23]) (Finset.card_pair h12)
        (hswap ▸ hS)
        (coveredDensity_le_bonferroni_pair (fun x hx => (hswap ▸ hS) x (Finset.mem_insert_of_mem hx)) h12)
        (fun r hr => by
          rcases Finset.mem_insert.mp hr with rfl | hr'
          · exact b13
          · rw [Finset.mem_singleton.mp hr']; exact b23)
    · -- edges (1,3), (2,3): c₃ dominates {c₁, c₂}
      have hswap : ({c₁, c₂, c₃} : Finset Congruence) = insert c₃ {c₁, c₂} := by
        ext x; simp [or_comm, or_left_comm]
      rw [hswap]
      exact triple_of_dominating_vertex (by simp [Ne.symm h13, Ne.symm h23]) (Finset.card_pair h12)
        (hswap ▸ hS)
        (coveredDensity_le_bonferroni_pair (fun x hx => (hswap ▸ hS) x (Finset.mem_insert_of_mem hx)) h12)
        (fun r hr => by
          rcases Finset.mem_insert.mp hr with rfl | hr'
          · exact b13.symm
          · rw [Finset.mem_singleton.mp hr']; exact b23.symm)
    · -- single edge (1,3): c₂ is isolated from {c₁, c₃}
      have hswap : ({c₁, c₂, c₃} : Finset Congruence) = insert c₂ {c₁, c₃} := by
        ext x; simp [or_left_comm]
      rw [hswap]
      exact triple_of_isolated_vertex (by simp [Ne.symm h12, h23]) (Finset.card_pair h13)
        (hswap ▸ hS)
        (coveredDensity_le_bonferroni_pair (fun x hx => (hswap ▸ hS) x (Finset.mem_insert_of_mem hx)) h13)
        (fun r hr => by
          rcases Finset.mem_insert.mp hr with rfl | hr'
          · exact b12
          · rw [Finset.mem_singleton.mp hr']; exact fun h => b23 h.symm)
    · -- single edge (2,3): c₁ is isolated from {c₂, c₃}
      exact triple_of_isolated_vertex (by simp [h12, h13]) (Finset.card_pair h23) hS
        (coveredDensity_le_bonferroni_pair (fun x hx => hS x (Finset.mem_insert_of_mem hx)) h23)
        (fun r hr => by
          rcases Finset.mem_insert.mp hr with rfl | hr'
          · exact fun h => b12 h.symm
          · rw [Finset.mem_singleton.mp hr']; exact fun h => b13 h.symm)
    · -- 0 edges: c₁ is isolated from {c₂, c₃}
      exact triple_of_isolated_vertex (by simp [h12, h13]) (Finset.card_pair h23) hS
        (coveredDensity_le_bonferroni_pair (fun x hx => hS x (Finset.mem_insert_of_mem hx)) h23)
        (fun r hr => by
          rcases Finset.mem_insert.mp hr with rfl | hr'
          · exact fun h => b12 h.symm
          · rw [Finset.mem_singleton.mp hr']; exact fun h => b13 h.symm)

/-! ## Elementary Symmetric Polynomials, Newton's Identity, and Single-Heavy-Cluster Monotonicity -/

/-- First elementary symmetric sum `e₁(xs) = ∑ x_i`. -/
def elemSym1 : List ℚ → ℚ
  | [] => 0
  | x :: xs => x + elemSym1 xs

/-- Second elementary symmetric sum `e₂(xs) = ∑_{i < j} x_i x_j`. -/
def elemSym2 : List ℚ → ℚ
  | [] => 0
  | x :: xs => x * elemSym1 xs + elemSym2 xs

/-- Third elementary symmetric sum `e₃(xs) = ∑_{i < j < k} x_i x_j x_k`. -/
def elemSym3 : List ℚ → ℚ
  | [] => 0
  | x :: xs => x * elemSym2 xs + elemSym3 xs

/-- Power sum of squares `∑ x_i^2`. -/
def sumSq : List ℚ → ℚ
  | [] => 0
  | x :: xs => x ^ 2 + sumSq xs

/-- Product `∏ (1 - x_i)`. -/
def compProd : List ℚ → ℚ
  | [] => 1
  | x :: xs => (1 - x) * compProd xs

theorem elemSym2_nonneg {xs : List ℚ} (hxs : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ elemSym2 xs := by
  induction xs with
  | nil => simp [elemSym2]
  | cons x rest ih =>
    have hx : 0 ≤ x := hxs x (by simp)
    have hr : ∀ y ∈ rest, 0 ≤ y := fun y hy => hxs y (by simp [hy])
    have he1 : 0 ≤ elemSym1 rest := by
      clear ih hx hxs
      induction rest with
      | nil => simp [elemSym1]
      | cons z zs ih1 =>
        simp only [elemSym1]
        linarith [hr z (by simp), ih1 (fun y hy => hr y (by simp [hy]))]
    simp only [elemSym2]
    nlinarith [ih hr]

/-- Simultaneous Bonferroni inequalities of orders `0, 1, 2, 3` for weights in `[0, 1]`. -/
theorem bonferroni_list_bounds {xs : List ℚ}
    (h0 : ∀ x ∈ xs, 0 ≤ x) (h1 : ∀ x ∈ xs, x ≤ 1) :
    (0 ≤ compProd xs ∧ compProd xs ≤ 1) ∧
      1 - elemSym1 xs ≤ compProd xs ∧
      compProd xs ≤ 1 - elemSym1 xs + elemSym2 xs ∧
      1 - elemSym1 xs + elemSym2 xs - elemSym3 xs ≤ compProd xs := by
  induction xs with
  | nil =>
    simp [compProd, elemSym1, elemSym2, elemSym3]
  | cons x rest ih =>
    have hx0 : 0 ≤ x := h0 x (by simp)
    have hx1 : x ≤ 1 := h1 x (by simp)
    rcases ih (fun y hy => h0 y (by simp [hy])) (fun y hy => h1 y (by simp [hy])) with
      ⟨⟨hp0, hp1⟩, hb1, hb2, hb3⟩
    simp only [compProd, elemSym1, elemSym2, elemSym3]
    refine ⟨⟨by nlinarith, by nlinarith⟩, ?_, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · nlinarith

/-- Newton's quadratic identity `e₁(xs)^2 = 2 e₂(xs) + ∑ x_i^2`. -/
theorem elemSym1_sq_eq (xs : List ℚ) :
    (elemSym1 xs) ^ 2 = 2 * elemSym2 xs + sumSq xs := by
  induction xs with
  | nil => simp [elemSym1, elemSym2, sumSq]
  | cons x rest ih =>
    simp only [elemSym1, elemSym2, sumSq]
    linarith [ih]

theorem one_sub_elemSym1_add_elemSym2_nonneg {xs : List ℚ} (hsq : sumSq xs ≤ 1) :
    0 ≤ 1 - elemSym1 xs + elemSym2 xs := by
  have hnewton := elemSym1_sq_eq xs
  have hsq_nonneg : 0 ≤ (elemSym1 xs - 1) ^ 2 := sq_nonneg (elemSym1 xs - 1)
  linarith

theorem elemSym1_append_cons (acc : List ℚ) (x : ℚ) (rest : List ℚ) :
    elemSym1 (acc ++ x :: rest) = elemSym1 (x :: (acc ++ rest)) := by
  induction acc with
  | nil => rfl
  | cons a as ih =>
    simp only [List.cons_append, elemSym1, ih]
    ring

theorem elemSym2_append_cons (acc : List ℚ) (x : ℚ) (rest : List ℚ) :
    elemSym2 (acc ++ x :: rest) = elemSym2 (x :: (acc ++ rest)) := by
  induction acc with
  | nil => rfl
  | cons a as ih =>
    simp only [List.cons_append, elemSym2, elemSym1_append_cons, ih, elemSym1]
    ring

theorem elemSym3_append_cons (acc : List ℚ) (x : ℚ) (rest : List ℚ) :
    elemSym3 (acc ++ x :: rest) = elemSym3 (x :: (acc ++ rest)) := by
  induction acc with
  | nil => rfl
  | cons a as ih =>
    simp only [List.cons_append, elemSym3, elemSym2_append_cons, ih, elemSym2]
    ring

theorem sumSq_append (xs ys : List ℚ) :
    sumSq (xs ++ ys) = sumSq xs + sumSq ys := by
  induction xs with
  | nil => simp [sumSq]
  | cons x rest ih =>
    simp only [List.cons_append, sumSq, ih]
    ring

/-- Auxiliary accumulator monotonicity for `e₁ - e₂ + e₃` with fixed `d₀ ∈ [0, 1]`. -/
theorem bonferroni_tail_mono_aux (d₀ : ℚ) (hd₀0 : 0 ≤ d₀) (hd₀1 : d₀ ≤ 1) :
    ∀ {ds ss : List ℚ}, List.Forall₂ (fun d s => 0 ≤ d ∧ d ≤ s) ds ss →
      ∀ (acc : List ℚ), (∀ a ∈ acc, 0 ≤ a) → sumSq acc + sumSq ss ≤ 1 →
        elemSym1 (d₀ :: (acc ++ ds)) - elemSym2 (d₀ :: (acc ++ ds)) +
            elemSym3 (d₀ :: (acc ++ ds)) ≤
          elemSym1 (d₀ :: (acc ++ ss)) - elemSym2 (d₀ :: (acc ++ ss)) +
            elemSym3 (d₀ :: (acc ++ ss)) := by
  intro ds ss hrel
  induction hrel with
  | nil =>
    intro acc _ _
    exact le_rfl
  | @cons d s ds' ss' hhead htail ih =>
    intro acc hacc hsq
    set r : List ℚ := acc ++ ds'
    have hds_nn : ∀ y ∈ ds', 0 ≤ y := by
      clear ih hsq hacc hhead
      induction htail with
      | nil => intro y hy; simp at hy
      | cons hh _ iht =>
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hh.1
        · exact iht y hy'
    have hds_sq_le : sumSq ds' ≤ sumSq ss' := by
      clear ih hsq hacc hhead hds_nn
      induction htail with
      | nil => simp [sumSq]
      | @cons a b _ _ hab _ iht =>
        simp only [sumSq]
        have hab2 : a ^ 2 ≤ b ^ 2 := by nlinarith [hab.1, hab.2]
        linarith
    have hr_nn : ∀ y ∈ r, 0 ≤ y := by
      intro y hy
      rcases List.mem_append.mp hy with h1 | h2
      · exact hacc y h1
      · exact hds_nn y h2
    have hr_sq : sumSq r ≤ 1 := by
      dsimp [r]
      rw [sumSq_append]
      simp only [sumSq] at hsq
      have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
      linarith
    have hderiv : 0 ≤ (1 - d₀) * (1 - elemSym1 r + elemSym2 r) + d₀ * elemSym2 r := by
      have h1 : 0 ≤ 1 - elemSym1 r + elemSym2 r := one_sub_elemSym1_add_elemSym2_nonneg hr_sq
      have h2 : 0 ≤ elemSym2 r := elemSym2_nonneg hr_nn
      nlinarith
    have hswap : ∀ x : ℚ,
        elemSym1 (d₀ :: (acc ++ x :: ds')) - elemSym2 (d₀ :: (acc ++ x :: ds')) +
          elemSym3 (d₀ :: (acc ++ x :: ds')) =
        (elemSym1 r - elemSym2 r + elemSym3 r + d₀ * (1 - elemSym1 r + elemSym2 r)) +
          x * ((1 - d₀) * (1 - elemSym1 r + elemSym2 r) + d₀ * elemSym2 r) := by
      intro x
      simp only [elemSym1, elemSym2, elemSym3, elemSym1_append_cons, elemSym2_append_cons,
        elemSym3_append_cons]
      dsimp [r]
      ring
    have hstep1 :
        elemSym1 (d₀ :: (acc ++ d :: ds')) - elemSym2 (d₀ :: (acc ++ d :: ds')) +
            elemSym3 (d₀ :: (acc ++ d :: ds')) ≤
          elemSym1 (d₀ :: (acc ++ s :: ds')) - elemSym2 (d₀ :: (acc ++ s :: ds')) +
            elemSym3 (d₀ :: (acc ++ s :: ds')) := by
      rw [hswap d, hswap s]
      nlinarith [hhead.2, hderiv]
    have hacc' : ∀ a ∈ acc ++ [s], 0 ≤ a := by
      intro a ha
      rcases List.mem_append.mp ha with h1 | h2
      · exact hacc a h1
      · simp only [List.mem_singleton] at h2
        subst h2
        linarith [hhead.1, hhead.2]
    have hsq' : sumSq (acc ++ [s]) + sumSq ss' ≤ 1 := by
      rw [sumSq_append]
      simp only [sumSq] at hsq ⊢
      linarith
    have hstep2 := ih (acc ++ [s]) hacc' hsq'
    simp only [List.append_assoc, List.singleton_append] at hstep2
    exact le_trans hstep1 hstep2

theorem sumSq_nonneg (xs : List ℚ) : 0 ≤ sumSq xs := by
  induction xs with
  | nil => simp [sumSq]
  | cons z zs ih =>
    simp only [sumSq]
    linarith [sq_nonneg z, ih]

theorem forall₂_mem_bounds {ds ss : List ℚ}
    (hrel : List.Forall₂ (fun d s => 0 ≤ d ∧ d ≤ s) ds ss)
    (hsq : sumSq ss ≤ 1) :
    ∀ x ∈ ds, 0 ≤ x ∧ x ≤ 1 := by
  induction hrel with
  | nil => intro x hx; simp at hx
  | @cons a b _ ss' hab _ iht =>
    simp only [sumSq] at hsq
    have hrest_nn : 0 ≤ sumSq ss' := sumSq_nonneg ss'
    have hb2 : b ^ 2 ≤ 1 := by linarith
    have hb1 : b ≤ 1 := by nlinarith [hab.1, hab.2, hb2]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact ⟨hab.1, le_trans hab.2 hb1⟩
    · exact iht (by linarith [sq_nonneg b]) x hrest

theorem compProd_nonneg_and_mono {xs ys : List ℚ}
    (hrel : List.Forall₂ (fun x y => 0 ≤ x ∧ x ≤ y ∧ y ≤ 1) xs ys) :
    0 ≤ compProd ys ∧ compProd ys ≤ compProd xs := by
  induction hrel with
  | nil => simp [compProd]
  | @cons x y _ _ hxy _ ih =>
    simp only [compProd]
    have h1y : 0 ≤ 1 - y := by linarith [hxy.2.2]
    have hyx : 1 - y ≤ 1 - x := by linarith [hxy.2.1]
    have h1x : 0 ≤ 1 - x := by linarith [h1y, hyx]
    exact ⟨mul_nonneg h1y ih.1, mul_le_mul hyx ih.2 ih.1 h1x⟩

/-- Pointwise single-heavy-cluster Bonferroni inequality: if `0 ≤ d₀ ≤ 1`, `d₀ ≤ s₀` (with `s₀`
arbitrarily large), and `0 ≤ d_i ≤ s_i ≤ 1` pointwise for all tail coordinates, then
`1 - (1 - d₀) ∏ (1 - d_i) ≤ e₁(s₀ :: ss) - e₂(s₀ :: ss) + e₃(s₀ :: ss)`.
Proof caps `s₀` at `c₀ = min s₀ 1`, compares `(1 - c₀) ∏ (1 - s_i) ≤ (1 - d₀) ∏ (1 - d_i)`,
applies `bonferroni_list_bounds` at degree `3` to `c₀ :: ss`, and restores `s₀ ≥ c₀` using
`0 ≤ compProd ss ≤ 1 - e₁(ss) + e₂(ss)`. -/
theorem one_sub_compProd_le_bonferroni_pointwise_single_heavy
    {d₀ s₀ : ℚ} {ds ss : List ℚ}
    (hd₀0 : 0 ≤ d₀) (hd₀1 : d₀ ≤ 1) (hds₀ : d₀ ≤ s₀)
    (hrel : List.Forall₂ (fun d s => 0 ≤ d ∧ d ≤ s ∧ s ≤ 1) ds ss) :
    1 - compProd (d₀ :: ds) ≤
      elemSym1 (s₀ :: ss) - elemSym2 (s₀ :: ss) + elemSym3 (s₀ :: ss) := by
  set c₀ : ℚ := min s₀ 1
  have hc₀0 : 0 ≤ c₀ := le_min (le_trans hd₀0 hds₀) (by norm_num)
  have hdc₀ : d₀ ≤ c₀ := le_min hds₀ hd₀1
  have hc₀1 : c₀ ≤ 1 := min_le_right s₀ 1
  have hc₀s₀ : c₀ ≤ s₀ := min_le_left s₀ 1
  have hmono : compProd (c₀ :: ss) ≤ compProd (d₀ :: ds) :=
    (compProd_nonneg_and_mono (List.Forall₂.cons ⟨hd₀0, hdc₀, hc₀1⟩ hrel)).2
  have hss_bds : ∀ s ∈ ss, 0 ≤ s ∧ s ≤ 1 := by
    clear hmono
    induction hrel with
    | nil => intro s hs; simp at hs
    | @cons d s _ _ hds _ ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨le_trans hds.1 hds.2.1, hds.2.2⟩
      · exact ih x hx'
  have hss0 : ∀ s ∈ ss, 0 ≤ s := fun s hs => (hss_bds s hs).1
  have hss1 : ∀ s ∈ ss, s ≤ 1 := fun s hs => (hss_bds s hs).2
  have hcs0 : ∀ x ∈ c₀ :: ss, 0 ≤ x := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hc₀0
    · exact hss0 x hx'
  have hcs1 : ∀ x ∈ c₀ :: ss, x ≤ 1 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hc₀1
    · exact hss1 x hx'
  have hb3 : 1 - elemSym1 (c₀ :: ss) + elemSym2 (c₀ :: ss) - elemSym3 (c₀ :: ss) ≤
      compProd (c₀ :: ss) :=
    (bonferroni_list_bounds hcs0 hcs1).2.2.2
  have htail_quad : 0 ≤ 1 - elemSym1 ss + elemSym2 ss := by
    have hb := bonferroni_list_bounds hss0 hss1
    linarith [hb.1.1, hb.2.2.1]
  have hrestore : elemSym1 (c₀ :: ss) - elemSym2 (c₀ :: ss) + elemSym3 (c₀ :: ss) ≤
      elemSym1 (s₀ :: ss) - elemSym2 (s₀ :: ss) + elemSym3 (s₀ :: ss) := by
    simp only [elemSym1, elemSym2, elemSym3]
    nlinarith [hc₀s₀, htail_quad]
  linarith

/-- Two-stage single-heavy-cluster Bonferroni inequality: if `0 ≤ d₀ ≤ 1`, `d₀ ≤ s₀` (with `s₀`
arbitrarily large), `0 ≤ d_i ≤ s_i` for all tail coordinates, and `∑ s_i^2 ≤ 1`, then
`1 - (1 - d₀) ∏ (1 - d_i) ≤ e₁(s₀ :: ss) - e₂(s₀ :: ss) + e₃(s₀ :: ss)`. -/
theorem one_sub_compProd_le_bonferroni_single_heavy
    {d₀ s₀ : ℚ} {ds ss : List ℚ}
    (hd₀0 : 0 ≤ d₀) (hd₀1 : d₀ ≤ 1) (hds₀ : d₀ ≤ s₀)
    (hrel : List.Forall₂ (fun d s => 0 ≤ d ∧ d ≤ s) ds ss)
    (hsq : sumSq ss ≤ 1) :
    1 - compProd (d₀ :: ds) ≤
      elemSym1 (s₀ :: ss) - elemSym2 (s₀ :: ss) + elemSym3 (s₀ :: ss) := by
  have hrel' : List.Forall₂ (fun d s => 0 ≤ d ∧ d ≤ s ∧ s ≤ 1) ds ss := by
    induction hrel with
    | nil => exact List.Forall₂.nil
    | @cons d s _ ss' hds _ ih =>
      simp only [sumSq] at hsq
      have hrest : 0 ≤ sumSq ss' := sumSq_nonneg ss'
      have hs2 : s ^ 2 ≤ 1 := by linarith
      have hs1 : s ≤ 1 := by nlinarith [hds.1, hds.2, hs2]
      exact List.Forall₂.cons ⟨hds.1, hds.2, hs1⟩ (ih (by linarith [sq_nonneg s]))
  exact one_sub_compProd_le_bonferroni_pointwise_single_heavy hd₀0 hd₀1 hds₀ hrel'

/-! ## Cross-Coprime Cluster Systems and Hub-Plus-Coprime-Tail Theorem -/

/-- A congruence system `C` is an internally non-coprime cluster if all moduli are `≥ 2`
and no two distinct congruences in `C` have coprime moduli. -/
def IsNonCoprimeCluster (C : Finset Congruence) : Prop :=
  ValidModuli C ∧ ∀ a ∈ C, ∀ b ∈ C, a ≠ b → ¬ Nat.Coprime a.modulus b.modulus

/-- Union of a list of congruence clusters. -/
def clusterUnion : List (Finset Congruence) → Finset Congruence
  | [] => ∅
  | C :: Cs => C ∪ clusterUnion Cs

/-- Two congruence sets are disjoint and cross-coprime in modulus. -/
def DisjointCrossCoprime (A B : Finset Congruence) : Prop :=
  Disjoint A B ∧ ∀ a ∈ A, ∀ b ∈ B, Nat.Coprime a.modulus b.modulus

/-- A list of clusters is pairwise disjoint and cross-coprime. -/
def PairwiseCrossCoprime (Cs : List (Finset Congruence)) : Prop :=
  Cs.Pairwise DisjointCrossCoprime

theorem validModuli_clusterUnion {Cs : List (Finset Congruence)}
    (hCs : ∀ C ∈ Cs, ValidModuli C) : ValidModuli (clusterUnion Cs) := by
  induction Cs with
  | nil => intro c hc; simp [clusterUnion] at hc
  | cons C rest ih =>
    simp only [clusterUnion]
    exact (hCs C (by simp)).union (ih (fun D hD => hCs D (by simp [hD])))

theorem disjointCrossCoprime_clusterUnion {C : Finset Congruence} {Cs : List (Finset Congruence)}
    (h : ∀ D ∈ Cs, DisjointCrossCoprime C D) :
    DisjointCrossCoprime C (clusterUnion Cs) := by
  induction Cs with
  | nil =>
    refine ⟨by simp [clusterUnion], fun a _ b hb => by simp [clusterUnion] at hb⟩
  | cons D rest ih =>
    rcases h D (by simp) with ⟨hd1, hc1⟩
    rcases ih (fun E hE => h E (by simp [hE])) with ⟨hd2, hc2⟩
    simp only [clusterUnion]
    refine ⟨Finset.disjoint_union_right.mpr ⟨hd1, hd2⟩, fun a ha b hb => ?_⟩
    rcases Finset.mem_union.mp hb with hb1 | hb2
    · exact hc1 a ha b hb1
    · exact hc2 a ha b hb2

theorem one_sub_coveredDensity_clusterUnion {Cs : List (Finset Congruence)}
    (hval : ∀ C ∈ Cs, ValidModuli C) (hpair : PairwiseCrossCoprime Cs) :
    1 - coveredDensity (clusterUnion Cs) = compProd (Cs.map coveredDensity) := by
  induction Cs with
  | nil =>
    simp [clusterUnion, compProd, coveredDensity, coveredCount, coveredSet, systemLcm]
  | cons C rest ih =>
    rw [PairwiseCrossCoprime, List.pairwise_cons] at hpair
    rcases disjointCrossCoprime_clusterUnion hpair.1 with ⟨_, hcross⟩
    have hvC : ValidModuli C := hval C (by simp)
    have hvR : ValidModuli (clusterUnion rest) :=
      validModuli_clusterUnion (fun D hD => hval D (by simp [hD]))
    simp only [clusterUnion, List.map_cons, compProd]
    rw [one_sub_coveredDensity_union hvC hvR hcross,
      ih (fun D hD => hval D (by simp [hD])) hpair.2]

theorem coprimeCliqueSums_clusterUnion {Cs : List (Finset Congruence)}
    (hcl : ∀ C ∈ Cs, IsNonCoprimeCluster C) (hpair : PairwiseCrossCoprime Cs) :
    reciprocalSum (clusterUnion Cs) = elemSym1 (Cs.map reciprocalSum) ∧
      coprimePairSum (clusterUnion Cs) = elemSym2 (Cs.map reciprocalSum) ∧
      coprimeTripleSum (clusterUnion Cs) = elemSym3 (Cs.map reciprocalSum) := by
  induction Cs with
  | nil =>
    simp [clusterUnion, elemSym1, elemSym2, elemSym3, reciprocalSum,
      coprimePairSum_empty, coprimeTripleSum_empty]
  | cons C rest ih =>
    rw [PairwiseCrossCoprime, List.pairwise_cons] at hpair
    rcases disjointCrossCoprime_clusterUnion hpair.1 with ⟨hdisj, hcross⟩
    rcases ih (fun D hD => hcl D (by simp [hD])) hpair.2 with ⟨ih1, ih2, ih3⟩
    have hC := hcl C (by simp)
    have hpC : coprimePairSum C = 0 :=
      coprimeCliqueSum_eq_zero_of_no_coprime (by omega) hC.2
    have htC : coprimeTripleSum C = 0 :=
      coprimeCliqueSum_eq_zero_of_no_coprime (by omega) hC.2
    simp only [clusterUnion, List.map_cons, elemSym1, elemSym2, elemSym3]
    have h1 := coprimeCliqueSum_union_of_coprime hdisj hcross 1
    have h2 := coprimeCliqueSum_union_of_coprime hdisj hcross 2
    have h3 := coprimeCliqueSum_union_of_coprime hdisj hcross 3
    have ha1 : natAntidiag 1 = {(0, 1), (1, 0)} := by decide
    have ha2 : natAntidiag 2 = {(0, 2), (1, 1), (2, 0)} := by decide
    have ha3 : natAntidiag 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} := by decide
    rw [ha1] at h1
    rw [ha2] at h2
    rw [ha3] at h3
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.succ_ne_self, false_and, and_false, or_self,
      not_false_eq_true, Finset.sum_singleton, coprimeCliqueSum_zero, coprimeCliqueSum_one] at h1 h2 h3
    change coprimeCliqueSum 2 C = 0 at hpC
    change coprimeCliqueSum 3 C = 0 at htC
    change coprimeCliqueSum 2 (clusterUnion rest) = elemSym2 (List.map reciprocalSum rest) at ih2
    change coprimeCliqueSum 3 (clusterUnion rest) = elemSym3 (List.map reciprocalSum rest) at ih3
    refine ⟨?_, ?_, ?_⟩
    · rw [h1, ih1]; ring
    · unfold coprimePairSum; rw [h2, hpC, ih1, ih2]; ring
    · unfold coprimeTripleSum; rw [h3, hpC, htC, ih1, ih2, ih3]; ring

/-- **Three-Cluster Theorem (Generalizing `ω(L) ≤ 3` to Arbitrary Prime Counts)**:
if `S = C₀ ∪ C₁ ∪ C₂` decomposes into three disjoint cross-coprime internally non-coprime
clusters such that `reciprocalSum C₁ ≤ 1` and `reciprocalSum C₂ ≤ 1` (with `reciprocalSum C₀`
completely unrestricted), then `coveredDensity (C₀ ∪ C₁ ∪ C₂) ≤ coprimeBonferroniBound (C₀ ∪ C₁ ∪ C₂)`. -/
theorem coveredDensity_le_bonferroni_of_three_clusters
    {C₀ C₁ C₂ : Finset Congruence}
    (h₀ : IsNonCoprimeCluster C₀) (h₁ : IsNonCoprimeCluster C₁) (h₂ : IsNonCoprimeCluster C₂)
    (h01 : DisjointCrossCoprime C₀ C₁) (h02 : DisjointCrossCoprime C₀ C₂)
    (h12 : DisjointCrossCoprime C₁ C₂)
    (hs₁ : reciprocalSum C₁ ≤ 1) (hs₂ : reciprocalSum C₂ ≤ 1) :
    coveredDensity (C₀ ∪ (C₁ ∪ C₂)) ≤ coprimeBonferroniBound (C₀ ∪ (C₁ ∪ C₂)) := by
  have hcl : ∀ C ∈ ([C₀, C₁, C₂] : List (Finset Congruence)), IsNonCoprimeCluster C := by
    intro C hC
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl <;> assumption
  have hpair : PairwiseCrossCoprime [C₀, C₁, C₂] := by
    simp [PairwiseCrossCoprime, h01, h02, h12]
  have hu : clusterUnion [C₀, C₁, C₂] = C₀ ∪ (C₁ ∪ C₂) := by
    simp [clusterUnion]
  have hdens := one_sub_coveredDensity_clusterUnion (fun C hC => (hcl C hC).1) hpair
  rcases coprimeCliqueSums_clusterUnion hcl hpair with ⟨he1, he2, he3⟩
  rw [hu] at hdens he1 he2 he3
  unfold coprimeBonferroniBound
  rw [he1, he2, he3]
  set d₀ := coveredDensity C₀
  set d₁ := coveredDensity C₁
  set d₂ := coveredDensity C₂
  set s₀ := reciprocalSum C₀
  set s₁ := reciprocalSum C₁
  set s₂ := reciprocalSum C₂
  change 1 - coveredDensity (C₀ ∪ (C₁ ∪ C₂)) = compProd [d₀, d₁, d₂] at hdens
  simp only [compProd] at hdens
  change coveredDensity (C₀ ∪ (C₁ ∪ C₂)) ≤
    elemSym1 [s₀, s₁, s₂] - elemSym2 [s₀, s₁, s₂] + elemSym3 [s₀, s₁, s₂]
  have hfact_bonf : elemSym1 [s₀, s₁, s₂] - elemSym2 [s₀, s₁, s₂] + elemSym3 [s₀, s₁, s₂] =
      1 - (1 - s₀) * (1 - s₁) * (1 - s₂) := by
    simp only [elemSym1, elemSym2, elemSym3]
    ring
  rw [hfact_bonf]
  have hd₀1 : d₀ ≤ 1 := coveredDensity_le_one h₀.1
  have hd₁1 : d₁ ≤ 1 := coveredDensity_le_one h₁.1
  have hd₂1 : d₂ ≤ 1 := coveredDensity_le_one h₂.1
  have hds₀ : d₀ ≤ s₀ := coveredDensity_le_reciprocalSum h₀.1
  have hds₁ : d₁ ≤ s₁ := coveredDensity_le_reciprocalSum h₁.1
  have hds₂ : d₂ ≤ s₂ := coveredDensity_le_reciprocalSum h₂.1
  have h1s1 : 0 ≤ 1 - s₁ := by linarith
  have h1s2 : 0 ≤ 1 - s₂ := by linarith
  have h1d0 : 0 ≤ 1 - d₀ := by linarith
  by_cases hs₀1 : s₀ ≤ 1
  · have hprod12 : (1 - s₁) * (1 - s₂) ≤ (1 - d₁) * (1 - d₂) :=
      mul_le_mul (by linarith) (by linarith) h1s2 (by linarith)
    have hprod012 : (1 - s₀) * ((1 - s₁) * (1 - s₂)) ≤ (1 - d₀) * ((1 - d₁) * (1 - d₂)) :=
      mul_le_mul (by linarith) hprod12 (mul_nonneg h1s1 h1s2) h1d0
    have hassoc1 : (1 - s₀) * (1 - s₁) * (1 - s₂) = (1 - s₀) * ((1 - s₁) * (1 - s₂)) := by ring
    have hassoc2 : (1 - d₀) * ((1 - d₁) * ((1 - d₂) * 1)) = (1 - d₀) * ((1 - d₁) * (1 - d₂)) := by ring
    linarith
  · have hneg : (1 - s₀) * (1 - s₁) * (1 - s₂) ≤ 0 := by
      have h12 : 0 ≤ (1 - s₁) * (1 - s₂) := mul_nonneg h1s1 h1s2
      nlinarith
    have hpos : 0 ≤ (1 - d₀) * ((1 - d₁) * ((1 - d₂) * 1)) := by
      have h12 : 0 ≤ (1 - d₁) * ((1 - d₂) * 1) := by nlinarith
      exact mul_nonneg h1d0 h12
    linarith

/-- **Pointwise Arbitrary-Length Single-Heavy-Cluster Theorem**:
if `C₀` is an internally non-coprime cluster (of unrestricted reciprocal sum) and `tail` is any
finite list of internally non-coprime clusters such that `C₀ :: tail` is pairwise disjoint and
cross-coprime and `reciprocalSum C ≤ 1` pointwise for every `C ∈ tail`, then
`coveredDensity (C₀ ∪ clusterUnion tail) ≤ coprimeBonferroniBound (C₀ ∪ clusterUnion tail)`. -/
theorem coveredDensity_le_bonferroni_of_pointwise_single_heavy_clusters
    {C₀ : Finset Congruence} {tail : List (Finset Congruence)}
    (h₀ : IsNonCoprimeCluster C₀)
    (htail : ∀ C ∈ tail, IsNonCoprimeCluster C)
    (hpair : PairwiseCrossCoprime (C₀ :: tail))
    (hpt : ∀ C ∈ tail, reciprocalSum C ≤ 1) :
    coveredDensity (C₀ ∪ clusterUnion tail) ≤
      coprimeBonferroniBound (C₀ ∪ clusterUnion tail) := by
  have hcl : ∀ C ∈ (C₀ :: tail), IsNonCoprimeCluster C := by
    intro C hC
    rcases List.mem_cons.mp hC with rfl | hC'
    · exact h₀
    · exact htail C hC'
  have hdens := one_sub_coveredDensity_clusterUnion (fun C hC => (hcl C hC).1) hpair
  rcases coprimeCliqueSums_clusterUnion hcl hpair with ⟨he1, he2, he3⟩
  simp only [clusterUnion, List.map_cons] at hdens he1 he2 he3
  unfold coprimeBonferroniBound
  rw [he1, he2, he3]
  have hrel : List.Forall₂ (fun d s => 0 ≤ d ∧ d ≤ s ∧ s ≤ 1)
      (tail.map coveredDensity) (tail.map reciprocalSum) := by
    rw [List.forall₂_map_right_iff, List.forall₂_map_left_iff]
    refine List.forall₂_same.mpr (fun C hC => ?_)
    exact ⟨coveredDensity_nonneg C, coveredDensity_le_reciprocalSum (htail C hC).1, hpt C hC⟩
  have hmain := one_sub_compProd_le_bonferroni_pointwise_single_heavy
    (coveredDensity_nonneg C₀) (coveredDensity_le_one h₀.1)
    (coveredDensity_le_reciprocalSum h₀.1) hrel
  linarith

theorem disjointCrossCoprime_symm {A B : Finset Congruence} (h : DisjointCrossCoprime A B) :
    DisjointCrossCoprime B A :=
  ⟨h.1.symm, fun b hb a ha => (h.2 a ha b hb).symm⟩

theorem clusterUnion_perm {Cs Ds : List (Finset Congruence)} (hp : Cs.Perm Ds) :
    clusterUnion Cs = clusterUnion Ds := by
  induction hp with
  | nil => rfl
  | cons C _ ih => simp [clusterUnion, ih]
  | swap A B rest =>
    simp only [clusterUnion]
    ext x
    simp only [Finset.mem_union]
    tauto
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem perm_single_heavy_of_no_two_heavy :
    ∀ (Cs : List (Finset Congruence)),
      (¬ ∃ pre A mid B post, Cs = pre ++ A :: mid ++ B :: post ∧
        1 < reciprocalSum A ∧ 1 < reciprocalSum B) →
      Cs = [] ∨ ∃ C₀ tail, Cs.Perm (C₀ :: tail) ∧ ∀ C ∈ tail, reciprocalSum C ≤ 1
  | [], _ => Or.inl rfl
  | C :: rest, hno => by
    by_cases hC : 1 < reciprocalSum C
    · refine Or.inr ⟨C, rest, List.Perm.refl _, fun D hD => ?_⟩
      by_contra hD_gt
      have hD_lt : 1 < reciprocalSum D := lt_of_not_ge hD_gt
      rcases List.mem_iff_append.mp hD with ⟨mid, post, rfl⟩
      exact hno ⟨[], C, mid, D, post, rfl, hC, hD_lt⟩
    · have hCle : reciprocalSum C ≤ 1 := le_of_not_gt hC
      have hno_rest : ¬ ∃ pre A mid B post, rest = pre ++ A :: mid ++ B :: post ∧
          1 < reciprocalSum A ∧ 1 < reciprocalSum B := by
        rintro ⟨pre, A, mid, B, post, rfl, hA, hB⟩
        exact hno ⟨C :: pre, A, mid, B, post, rfl, hA, hB⟩
      rcases perm_single_heavy_of_no_two_heavy rest hno_rest with rfl | ⟨C₀, tail', hp, htail'⟩
      · exact Or.inr ⟨C, [], List.Perm.refl _, fun _ h => by simp at h⟩
      · refine Or.inr ⟨C₀, C :: tail',
          (hp.cons C).trans (List.Perm.swap C₀ C tail'), fun D hD => ?_⟩
        rcases List.mem_cons.mp hD with rfl | hD'
        · exact hCle
        · exact htail' D hD'

/-- **Necessity of Two Heavy Clusters for Bonferroni Failure on Complete Multipartite Coprime Graphs**:
for any finite list `Cs` of pairwise disjoint cross-coprime internally non-coprime clusters, if
`coprimeBonferroniBound (clusterUnion Cs) < coveredDensity (clusterUnion Cs)`, then `Cs` contains
two distinct clusters (`Cs = pre ++ A :: mid ++ B :: post`) each having `1 < reciprocalSum`. -/
theorem exists_two_heavy_clusters_of_bonferroni_failure
    {Cs : List (Finset Congruence)}
    (hcl : ∀ C ∈ Cs, IsNonCoprimeCluster C)
    (hpair : PairwiseCrossCoprime Cs)
    (hfail : coprimeBonferroniBound (clusterUnion Cs) < coveredDensity (clusterUnion Cs)) :
    ∃ pre A mid B post, Cs = pre ++ A :: mid ++ B :: post ∧
      1 < reciprocalSum A ∧ 1 < reciprocalSum B := by
  by_contra hno
  rcases perm_single_heavy_of_no_two_heavy Cs hno with rfl | ⟨C₀, tail, hp, hpt⟩
  · simp [clusterUnion, coveredDensity, coveredCount, coveredSet, systemLcm,
      coprimeBonferroniBound_empty] at hfail
  · have hcl' : ∀ C ∈ (C₀ :: tail), IsNonCoprimeCluster C :=
      fun C hC => hcl C (hp.symm.subset hC)
    have hpair' : PairwiseCrossCoprime (C₀ :: tail) :=
      hp.pairwise hpair (fun h => disjointCrossCoprime_symm h)
    have hu : clusterUnion Cs = C₀ ∪ clusterUnion tail := by
      simpa [clusterUnion] using clusterUnion_perm hp
    have hle := coveredDensity_le_bonferroni_of_pointwise_single_heavy_clusters
      (hcl' C₀ (by simp)) (fun C hC => hcl' C (by simp [hC])) hpair' hpt
    rw [← hu] at hle
    exact not_lt_of_ge hle hfail

/-- **Arbitrary-Length `ℓ²` Single-Heavy-Cluster Corollary**:
if `C₀` is an internally non-coprime cluster (of unrestricted reciprocal sum) and `tail` is any
finite list of internally non-coprime clusters such that `C₀ :: tail` is pairwise disjoint and
cross-coprime and `∑_{C ∈ tail} (reciprocalSum C)^2 ≤ 1`, then
`coveredDensity (C₀ ∪ clusterUnion tail) ≤ coprimeBonferroniBound (C₀ ∪ clusterUnion tail)`. -/
theorem coveredDensity_le_bonferroni_of_single_heavy_clusters
    {C₀ : Finset Congruence} {tail : List (Finset Congruence)}
    (h₀ : IsNonCoprimeCluster C₀)
    (htail : ∀ C ∈ tail, IsNonCoprimeCluster C)
    (hpair : PairwiseCrossCoprime (C₀ :: tail))
    (hsq : sumSq (tail.map reciprocalSum) ≤ 1) :
    coveredDensity (C₀ ∪ clusterUnion tail) ≤
      coprimeBonferroniBound (C₀ ∪ clusterUnion tail) := by
  refine coveredDensity_le_bonferroni_of_pointwise_single_heavy_clusters h₀ htail hpair (fun C hC => ?_)
  have hmem : reciprocalSum C ∈ tail.map reciprocalSum := List.mem_map_of_mem hC
  rcases List.mem_iff_append.mp hmem with ⟨pre, post, heq⟩
  have hsq' : sumSq (pre ++ reciprocalSum C :: post) ≤ 1 := heq ▸ hsq
  rw [sumSq_append] at hsq'
  simp only [sumSq] at hsq'
  have hpre : 0 ≤ sumSq pre := sumSq_nonneg pre
  have hpost : 0 ≤ sumSq post := sumSq_nonneg post
  have hc2 : (reciprocalSum C) ^ 2 ≤ 1 := by linarith
  have hc0 : 0 ≤ reciprocalSum C :=
    le_trans (coveredDensity_nonneg C) (coveredDensity_le_reciprocalSum (htail C hC).1)
  nlinarith

/-- Telescoping bound `∑_{n=2}^M 1 / n^2 ≤ 1` over `ℚ`. -/
theorem sum_inv_sq_Ico_le_one (M : ℕ) :
    ∑ n ∈ Finset.Ico 2 (M + 1), ((1 : ℚ) / (n : ℚ)) ^ 2 ≤ 1 := by
  have htele : ∀ K : ℕ, 1 ≤ K →
      ∑ n ∈ Finset.Ico 2 (K + 1), ((1 : ℚ) / (n : ℚ)) ^ 2 ≤ 1 - (1 : ℚ) / (K : ℚ) := by
    intro K hK
    induction K with
    | zero => omega
    | succ m ih =>
      by_cases hm : 1 ≤ m
      · have hprev := ih hm
        have hins : Finset.Ico 2 (m + 2) = insert (m + 1) (Finset.Ico 2 (m + 1)) := by
          ext x
          simp only [Finset.mem_Ico, Finset.mem_insert]
          omega
        have hnot : (m + 1) ∉ Finset.Ico 2 (m + 1) := by simp
        rw [hins, Finset.sum_insert hnot]
        have hstep : ((1 : ℚ) / ((m + 1 : ℕ) : ℚ)) ^ 2 ≤
            (1 : ℚ) / (m : ℚ) - (1 : ℚ) / ((m + 1 : ℕ) : ℚ) := by
          have hm0 : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr (by omega)
          have hm1 : (0 : ℚ) < ((m + 1 : ℕ) : ℚ) := by positivity
          have hdiff : (1 : ℚ) / (m : ℚ) - (1 : ℚ) / ((m + 1 : ℕ) : ℚ) -
              ((1 : ℚ) / ((m + 1 : ℕ) : ℚ)) ^ 2 =
              (1 : ℚ) / ((m : ℚ) * ((m + 1 : ℕ) : ℚ) ^ 2) := by
            push_cast
            field_simp
            ring
          have hpos : (0 : ℚ) ≤ (1 : ℚ) / ((m : ℚ) * ((m + 1 : ℕ) : ℚ) ^ 2) := by positivity
          linarith
        linarith
      · have hm0 : m = 0 := by omega
        subst hm0
        simp
  by_cases hM : 1 ≤ M
  · have h1 := htele M hM
    have hpos : (0 : ℚ) ≤ (1 : ℚ) / (M : ℚ) := by positivity
    linarith
  · have hM0 : M = 0 := by omega
    subst hM0
    simp

theorem sum_sq_reciprocals_le_one_of_distinct {T : Finset Congruence}
    (hval : ValidModuli T) (hdist : IsDistinctModuli T) :
    ∑ c ∈ T, ((1 : ℚ) / (c.modulus : ℚ)) ^ 2 ≤ 1 := by
  set M := T.sup Congruence.modulus
  have hinj : Set.InjOn Congruence.modulus (T : Set Congruence) :=
    fun a ha b hb h => hdist a ha b hb h
  have hsub : T.image Congruence.modulus ⊆ Finset.Ico 2 (M + 1) := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨c, hc, rfl⟩
    have hle : c.modulus ≤ M := Finset.le_sup (f := Congruence.modulus) hc
    exact Finset.mem_Ico.mpr ⟨hval c hc, by omega⟩
  have himg : ∑ c ∈ T, ((1 : ℚ) / (c.modulus : ℚ)) ^ 2 =
      ∑ n ∈ T.image Congruence.modulus, ((1 : ℚ) / (n : ℚ)) ^ 2 := by
    rw [Finset.sum_image hinj]
  rw [himg]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)) ?_
  exact sum_inv_sq_Ico_le_one M

/-- **Hub-Plus-Coprime-Tail Corollary (Split-Graph Special Case of Majchrzak §4, Independent Formalization)**:
let `H` be any internally non-coprime valid congruence system (with completely unrestricted
reciprocal sum, e.g., any finite collection of even moduli), and let `T` be any finite set of
distinct valid congruences whose moduli are pairwise coprime and each coprime to every modulus
in `H`, with `Disjoint H T`. Then
`coveredDensity (H ∪ T) ≤ coprimeBonferroniBound (H ∪ T)`,
and hence `coprimeBonferroniBound (H ∪ T) < 1 → ¬ CoversAllInt (H ∪ T)`. -/
theorem coveredDensity_le_bonferroni_of_hub_plus_coprime_tail
    {H T : Finset Congruence}
    (hH : IsNonCoprimeCluster H)
    (hTval : ValidModuli T) (hTdist : IsDistinctModuli T)
    (hTcop : IsPairwiseCoprimeModuli T)
    (hdisj : Disjoint H T)
    (hcross : ∀ a ∈ H, ∀ t ∈ T, Nat.Coprime a.modulus t.modulus) :
    coveredDensity (H ∪ T) ≤ coprimeBonferroniBound (H ∪ T) := by
  classical
  set ts : List Congruence := T.toList
  set tail : List (Finset Congruence) := ts.map (fun c => ({c} : Finset Congruence))
  have htail_union : clusterUnion tail = T := by
    have hgen : ∀ l : List Congruence,
        clusterUnion (l.map (fun c => ({c} : Finset Congruence))) = l.toFinset := by
      intro l
      induction l with
      | nil => simp [clusterUnion]
      | cons c cs ih => simp [clusterUnion, ih]
    dsimp [tail, ts]
    rw [hgen, Finset.toList_toFinset]
  have htail_cl : ∀ C ∈ tail, IsNonCoprimeCluster C := by
    intro C hC
    rcases List.mem_map.mp hC with ⟨c, hc, rfl⟩
    have hcT : c ∈ T := Finset.mem_toList.mp hc
    refine ⟨fun x hx => by rw [Finset.mem_singleton.mp hx]; exact hTval c hcT,
      fun a ha b hb hne => ?_⟩
    rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at hne
    exact False.elim (hne rfl)
  have hpair : PairwiseCrossCoprime (H :: tail) := by
    rw [PairwiseCrossCoprime, List.pairwise_cons]
    refine ⟨?_, ?_⟩
    · intro C hC
      rcases List.mem_map.mp hC with ⟨c, hc, rfl⟩
      have hcT : c ∈ T := Finset.mem_toList.mp hc
      refine ⟨Finset.disjoint_singleton_right.mpr (fun hcH => Finset.disjoint_left.mp hdisj hcH hcT),
        fun a ha b hb => ?_⟩
      rw [Finset.mem_singleton.mp hb]
      exact hcross a ha c hcT
    · dsimp [tail]
      rw [List.pairwise_map]
      have hpw_gen : ∀ l : List Congruence, l.Nodup → (∀ c ∈ l, c ∈ T) →
          l.Pairwise (fun a b => DisjointCrossCoprime {a} {b}) := by
        intro l hnd hsub
        induction l with
        | nil => simp
        | cons c cs ih =>
          rw [List.nodup_cons] at hnd
          rw [List.pairwise_cons]
          refine ⟨fun d hd => ?_, ih hnd.2 (fun x hx => hsub x (by simp [hx]))⟩
          have hne : c ≠ d := fun h => hnd.1 (h ▸ hd)
          refine ⟨by simp [hne], fun a ha b hb => ?_⟩
          rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
          exact hTcop c (hsub c (by simp)) d (hsub d (by simp [hd])) hne
      exact hpw_gen T.toList (Finset.nodup_toList T) (fun c hc => Finset.mem_toList.mp hc)
  have hsq : sumSq (tail.map reciprocalSum) ≤ 1 := by
    have hsum_eq : sumSq (tail.map reciprocalSum) =
        ∑ c ∈ T, ((1 : ℚ) / (c.modulus : ℚ)) ^ 2 := by
      have hgen : ∀ l : List Congruence, l.Nodup →
          sumSq ((l.map (fun c => ({c} : Finset Congruence))).map reciprocalSum) =
            ∑ c ∈ l.toFinset, ((1 : ℚ) / (c.modulus : ℚ)) ^ 2 := by
        intro l hnd
        induction l with
        | nil => simp [sumSq]
        | cons c cs ih =>
          rw [List.nodup_cons] at hnd
          simp only [List.map_cons, sumSq, List.toFinset_cons]
          have hnot : c ∉ cs.toFinset := by simpa using hnd.1
          rw [Finset.sum_insert hnot, ← ih hnd.2]
          congr 1
          unfold reciprocalSum
          simp
      dsimp [tail, ts]
      rw [hgen T.toList (Finset.nodup_toList T), Finset.toList_toFinset]
    rw [hsum_eq]
    exact sum_sq_reciprocals_le_one_of_distinct hTval hTdist
  rw [← htail_union]
  exact coveredDensity_le_bonferroni_of_single_heavy_clusters hH htail_cl hpair hsq

/-! ## Separation Beyond Chordal Coprime Graphs via Induced `4`-Cycles -/

/-- `S` contains an induced `4`-cycle `a₁ - b₁ - a₂ - b₂ - a₁` in its coprime graph
(four pairwise distinct congruences with `a₁, a₂` internally non-coprime, `b₁, b₂` internally
non-coprime, and all four cross-pairs `(a_i, b_j)` coprime), witnessing that the coprime graph
of `S` is **not chordal** (outside Majchrzak's §4 chordal coprime-graph hypothesis). -/
def HasInducedCoprimeFourCycle (S : Finset Congruence) : Prop :=
  ∃ a₁ ∈ S, ∃ a₂ ∈ S, ∃ b₁ ∈ S, ∃ b₂ ∈ S,
    a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ a₁ ≠ b₁ ∧ a₁ ≠ b₂ ∧ a₂ ≠ b₁ ∧ a₂ ≠ b₂ ∧
      ¬ Nat.Coprime a₁.modulus a₂.modulus ∧
      ¬ Nat.Coprime b₁.modulus b₂.modulus ∧
      Nat.Coprime a₁.modulus b₁.modulus ∧
      Nat.Coprime a₁.modulus b₂.modulus ∧
      Nat.Coprime a₂.modulus b₁.modulus ∧
      Nat.Coprime a₂.modulus b₂.modulus

/-- Any two disjoint cross-coprime internally non-coprime clusters `C₀, C₁ ⊆ S` of cardinalities
`|C₀| ≥ 2` and `|C₁| ≥ 2` produce an induced `4`-cycle in the coprime graph of `S`. -/
theorem hasInducedCoprimeFourCycle_of_two_multi_clusters
    {C₀ C₁ S : Finset Congruence}
    (h₀ : IsNonCoprimeCluster C₀) (h₁ : IsNonCoprimeCluster C₁)
    (h01 : DisjointCrossCoprime C₀ C₁)
    (hcard₀ : 2 ≤ C₀.card) (hcard₁ : 2 ≤ C₁.card)
    (hsub₀ : C₀ ⊆ S) (hsub₁ : C₁ ⊆ S) :
    HasInducedCoprimeFourCycle S := by
  rcases Finset.one_lt_card.mp (by omega : 1 < C₀.card) with ⟨a₁, ha₁, a₂, ha₂, hne_a⟩
  rcases Finset.one_lt_card.mp (by omega : 1 < C₁.card) with ⟨b₁, hb₁, b₂, hb₂, hne_b⟩
  have hne11 : a₁ ≠ b₁ := fun h => Finset.disjoint_left.mp h01.1 ha₁ (h ▸ hb₁)
  have hne12 : a₁ ≠ b₂ := fun h => Finset.disjoint_left.mp h01.1 ha₁ (h ▸ hb₂)
  have hne21 : a₂ ≠ b₁ := fun h => Finset.disjoint_left.mp h01.1 ha₂ (h ▸ hb₁)
  have hne22 : a₂ ≠ b₂ := fun h => Finset.disjoint_left.mp h01.1 ha₂ (h ▸ hb₂)
  exact ⟨a₁, hsub₀ ha₁, a₂, hsub₀ ha₂, b₁, hsub₁ hb₁, b₂, hsub₁ hb₂,
    hne_a, hne_b, hne11, hne12, hne21, hne22,
    h₀.2 a₁ ha₁ a₂ ha₂ hne_a, h₁.2 b₁ hb₁ b₂ hb₂ hne_b,
    h01.2 a₁ ha₁ b₁ hb₁, h01.2 a₁ ha₁ b₂ hb₂,
    h01.2 a₂ ha₂ b₁ hb₁, h01.2 a₂ ha₂ b₂ hb₂⟩

/-- **Non-Chordal Pointwise Single-Heavy-Cluster Bonferroni Theorem**:
whenever `C₀` (`|C₀| ≥ 2`, unrestricted `reciprocalSum C₀`) and a non-empty tail `C₁ :: rest`
with `|C₁| ≥ 2` form pairwise disjoint cross-coprime internally non-coprime clusters satisfying
`reciprocalSum C ≤ 1` pointwise for every `C ∈ C₁ :: rest`, the union
`S = C₀ ∪ clusterUnion (C₁ :: rest)` has a **non-chordal** coprime graph
(`HasInducedCoprimeFourCycle S`) and nevertheless satisfies
`coveredDensity S ≤ coprimeBonferroniBound S`. -/
theorem nonchordal_single_heavy_cluster_bonferroni
    {C₀ C₁ : Finset Congruence} {rest : List (Finset Congruence)}
    (h₀ : IsNonCoprimeCluster C₀) (hcard₀ : 2 ≤ C₀.card)
    (htail : ∀ C ∈ (C₁ :: rest), IsNonCoprimeCluster C)
    (hcard₁ : 2 ≤ C₁.card)
    (hpair : PairwiseCrossCoprime (C₀ :: C₁ :: rest))
    (hpt : ∀ C ∈ (C₁ :: rest), reciprocalSum C ≤ 1) :
    HasInducedCoprimeFourCycle (C₀ ∪ clusterUnion (C₁ :: rest)) ∧
      coveredDensity (C₀ ∪ clusterUnion (C₁ :: rest)) ≤
        coprimeBonferroniBound (C₀ ∪ clusterUnion (C₁ :: rest)) := by
  have h01 : DisjointCrossCoprime C₀ C₁ := by
    rw [PairwiseCrossCoprime, List.pairwise_cons] at hpair
    exact hpair.1 C₁ (by simp)
  have hsub₁ : C₁ ⊆ C₀ ∪ clusterUnion (C₁ :: rest) := by
    intro x hx
    simp only [clusterUnion, Finset.mem_union]
    exact Or.inr (Or.inl hx)
  exact ⟨hasInducedCoprimeFourCycle_of_two_multi_clusters h₀ (htail C₁ (by simp)) h01
      hcard₀ hcard₁ Finset.subset_union_left hsub₁,
    coveredDensity_le_bonferroni_of_pointwise_single_heavy_clusters h₀ htail hpair hpt⟩

end TruthMines.SmoothCoveringSystems

