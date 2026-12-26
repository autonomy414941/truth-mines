module

public import TruthMines.Results.WeakTilingSmallIntegerSets.HexagonCertificate

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.WeakTilingSmallIntegerSets

open scoped BigOperators Classical
open Polynomial

/-! ## 7-Point Weak Tiles and the Complete `|A| ≤ 7` Cyclic Theorem -/

/-- Type `δ` partition (`R_5 + R_2`) of a 7-element set `A` at divisor `s`. -/
def IsSplit5_2 {N : ℕ} (s : ℕ) (A : Finset (ZMod N)) : Prop :=
  ∃ P₅ Q₂ : Finset (ZMod N),
    Disjoint P₅ Q₂ ∧ P₅ ∪ Q₂ = A ∧
    IsRpBlock 5 s ZMod.val P₅ ∧ IsRpBlock 2 s ZMod.val Q₂

/-- Type `ε` partition (`R_3 + R_2 + R_2`) of a 7-element set `A` at divisor `s`. -/
def IsSplit3_2_2 {N : ℕ} (s : ℕ) (A : Finset (ZMod N)) : Prop :=
  ∃ T₃ Q₁ Q₂ : Finset (ZMod N),
    Disjoint T₃ Q₁ ∧ Disjoint T₃ Q₂ ∧ Disjoint Q₁ Q₂ ∧
    T₃ ∪ Q₁ ∪ Q₂ = A ∧
    IsRpBlock 3 s ZMod.val T₃ ∧
    IsRpBlock 2 s ZMod.val Q₁ ∧
    IsRpBlock 2 s ZMod.val Q₂

/-- Type `ζ` single-block template (`Z_1` or `Z_2`) of a 7-element set `A` at divisor `s`. -/
def IsTemplateSplit7 {N : ℕ} (s : ℕ) (A : Finset (ZMod N)) : Prop :=
  ∃ T : Finset ℕ, (T = templateZ1 ∨ T = templateZ2) ∧ IsTemplate30Block T s ZMod.val A

/-- Exhaustive partition classification for `|A| = 7` at any `s ∈ S_N(A)`. -/
lemma classify_partition_card_7 {N s : ℕ} {A : Finset (ZMod N)}
    (hA7 : A.card = 7) (hs : s ∈ cyclotomicDivisors N A) :
    IsRpBlock 7 s ZMod.val A ∨
    IsSplit5_2 s A ∨
    IsSplit3_2_2 s A ∨
    IsTemplateSplit7 s A := by
  obtain ⟨P, hdisj, hunion, hsum_card, hcls⟩ :=
    exists_classified_partition_le_7 (by omega) hs
  have hB_subA : ∀ B ∈ P, B ⊆ A := fun B hB x hx => by
    rw [← hunion]; exact Finset.mem_biUnion.mpr ⟨B, hB, hx⟩
  have hB_ge2 : ∀ B ∈ P, 2 ≤ B.card := fun B hB => by
    have := classified_block_card (hcls B hB); omega
  have hB_ne6 : ∀ B ∈ P, B.card ≠ 6 := by
    intro B hBP hB6
    have hrest : ∑ C ∈ P.erase B, C.card + B.card = 7 := by
      rw [Finset.sum_erase_add _ _ hBP, hsum_card, hA7]
    have hrest1 : ∑ C ∈ P.erase B, C.card = 1 := by omega
    have hne : (P.erase B).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Finset.sum_empty] at hrest1; omega
    rcases hne with ⟨C, hC⟩
    have hC_ge2 := hB_ge2 C (Finset.mem_of_mem_erase hC)
    have hC_le1 : C.card ≤ ∑ D ∈ P.erase B, D.card :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hC
    omega
  have extract2 : ∀ C ∈ P, C.card = 2 → IsRpBlock 2 s ZMod.val C := by
    intro C hCP hc2
    rcases hcls C hCP with h2 | h3 | h5 | h7 | h53 | hz1 | hz2
    · exact h2
    · have := h3.2.2.1; omega
    · have := h5.2.2.1; omega
    · have := h7.2.2.1; omega
    · have : C.card = 6 := h53.2.1.trans (by decide); omega
    · have : C.card = 7 := hz1.2.1.trans (by decide); omega
    · have : C.card = 7 := hz2.2.1.trans (by decide); omega
  have extract3 : ∀ C ∈ P, C.card = 3 → IsRpBlock 3 s ZMod.val C := by
    intro C hCP hc3
    rcases hcls C hCP with h2 | h3 | h5 | h7 | h53 | hz1 | hz2
    · have := h2.2.2.1; omega
    · exact h3
    · have := h5.2.2.1; omega
    · have := h7.2.2.1; omega
    · have : C.card = 6 := h53.2.1.trans (by decide); omega
    · have : C.card = 7 := hz1.2.1.trans (by decide); omega
    · have : C.card = 7 := hz2.2.1.trans (by decide); omega
  have extract5 : ∀ C ∈ P, C.card = 5 → IsRpBlock 5 s ZMod.val C := by
    intro C hCP hc5
    rcases hcls C hCP with h2 | h3 | h5 | h7 | h53 | hz1 | hz2
    · have := h2.2.2.1; omega
    · have := h3.2.2.1; omega
    · exact h5
    · have := h7.2.2.1; omega
    · have : C.card = 6 := h53.2.1.trans (by decide); omega
    · have : C.card = 7 := hz1.2.1.trans (by decide); omega
    · have : C.card = 7 := hz2.2.1.trans (by decide); omega
  by_cases hex7 : ∃ B ∈ P, B.card = 7
  · rcases hex7 with ⟨B, hBP, hB7⟩
    have hBA : B = A := Finset.eq_of_subset_of_card_le (hB_subA B hBP) (by omega)
    rw [← hBA]
    rcases hcls B hBP with h2 | h3 | h5 | h7 | h53 | hz1 | hz2
    · have := h2.2.2.1; omega
    · have := h3.2.2.1; omega
    · have := h5.2.2.1; omega
    · exact Or.inl h7
    · have : B.card = 6 := h53.2.1.trans (by decide); omega
    · exact Or.inr (Or.inr (Or.inr ⟨templateZ1, Or.inl rfl, hz1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨templateZ2, Or.inr rfl, hz2⟩))
  · push Not at hex7
    by_cases hex5 : ∃ B ∈ P, B.card = 5
    · right; left
      rcases hex5 with ⟨B, hBP, hB5⟩
      have hrest : ∑ C ∈ P.erase B, C.card + B.card = 7 := by
        rw [Finset.sum_erase_add _ _ hBP, hsum_card, hA7]
      have hrest2 : ∑ C ∈ P.erase B, C.card = 2 := by omega
      have her_card1 : (P.erase B).card = 1 := by
        have hlo : 2 * (P.erase B).card ≤ ∑ C ∈ P.erase B, C.card := by
          calc 2 * (P.erase B).card = ∑ _C ∈ P.erase B, 2 := by
                rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ C ∈ P.erase B, C.card :=
                Finset.sum_le_sum (fun C hC => hB_ge2 C (Finset.mem_of_mem_erase hC))
        by_contra hne1
        have h0 : (P.erase B).card = 0 := by omega
        rw [Finset.card_eq_zero.mp h0, Finset.sum_empty] at hrest2
        omega
      rcases Finset.card_eq_one.mp her_card1 with ⟨Q, hQ_eq⟩
      have hQ_er : Q ∈ P.erase B := by rw [hQ_eq]; exact Finset.mem_singleton_self Q
      have hQP : Q ∈ P := Finset.mem_of_mem_erase hQ_er
      have hQB_ne : Q ≠ B := (Finset.mem_erase.mp hQ_er).1
      have hQ2 : Q.card = 2 := by
        rw [hQ_eq, Finset.sum_singleton] at hrest2; exact hrest2
      have hP_pair : P = {B, Q} := by
        ext C
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hCP
          by_cases hCB : C = B
          · exact Or.inl hCB
          · right
            have : C ∈ P.erase B := Finset.mem_erase.mpr ⟨hCB, hCP⟩
            rwa [hQ_eq, Finset.mem_singleton] at this
        · rintro (rfl | rfl)
          · exact hBP
          · exact hQP
      have hdisjBQ : Disjoint B Q := hdisj hBP hQP hQB_ne.symm
      have hunionBQ : B ∪ Q = A := by
        ext x; rw [← hunion, hP_pair]; simp
      exact ⟨B, Q, hdisjBQ, hunionBQ, extract5 B hBP hB5, extract2 Q hQP hQ2⟩
    · right; right; left
      push Not at hex5
      have hB_23 : ∀ B ∈ P, B.card = 2 ∨ B.card = 3 := by
        intro B hB
        have hbc := classified_block_card (hcls B hB)
        have hle7 : B.card ≤ 7 := (Finset.card_le_card (hB_subA B hB)).trans_eq hA7
        have := hex7 B hB
        have := hex5 B hB
        have := hB_ne6 B hB
        omega
      have hP_card3 : P.card = 3 := by
        have hge2' : ∀ B ∈ P, 2 ≤ B.card := fun B hB => by rcases hB_23 B hB with h | h <;> omega
        have hle3' : ∀ B ∈ P, B.card ≤ 3 := fun B hB => by rcases hB_23 B hB with h | h <;> omega
        have hlo : 2 * P.card ≤ ∑ B ∈ P, B.card := by
          calc 2 * P.card = ∑ _B ∈ P, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ B ∈ P, B.card := Finset.sum_le_sum hge2'
        have hhi : ∑ B ∈ P, B.card ≤ 3 * P.card := by
          calc ∑ B ∈ P, B.card ≤ ∑ _B ∈ P, 3 := Finset.sum_le_sum hle3'
            _ = 3 * P.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        omega
      rcases Finset.card_eq_three.mp hP_card3 with ⟨B₁, B₂, B₃, h12, h13, h23, hP_eq⟩
      have hB₁P : B₁ ∈ P := by rw [hP_eq]; simp
      have hB₂P : B₂ ∈ P := by rw [hP_eq]; simp
      have hB₃P : B₃ ∈ P := by rw [hP_eq]; simp
      have hd12 : Disjoint B₁ B₂ := hdisj hB₁P hB₂P h12
      have hd13 : Disjoint B₁ B₃ := hdisj hB₁P hB₃P h13
      have hd23 : Disjoint B₂ B₃ := hdisj hB₂P hB₃P h23
      have hunion123 : B₁ ∪ B₂ ∪ B₃ = A := by
        ext x; rw [← hunion, hP_eq]; simp
      have hsum123 : B₁.card + B₂.card + B₃.card = 7 := by
        have h12_u : (B₁ ∪ B₂).card = B₁.card + B₂.card := Finset.card_union_of_disjoint hd12
        have hd12_3 : Disjoint (B₁ ∪ B₂) B₃ := Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩
        have h123_u : (B₁ ∪ B₂ ∪ B₃).card = (B₁ ∪ B₂).card + B₃.card :=
          Finset.card_union_of_disjoint hd12_3
        rw [hunion123, hA7, h12_u] at h123_u
        exact h123_u.symm
      rcases hB_23 B₁ hB₁P with c1_2 | c1_3 <;>
      rcases hB_23 B₂ hB₂P with c2_2 | c2_3 <;>
      rcases hB_23 B₃ hB₃P with c3_2 | c3_3
      · omega
      · refine ⟨B₃, B₁, B₂, hd13.symm, hd23.symm, hd12, ?_,
          extract3 B₃ hB₃P c3_3, extract2 B₁ hB₁P c1_2, extract2 B₂ hB₂P c2_2⟩
        ext x; rw [← hunion123]; simp; tauto
      · refine ⟨B₂, B₁, B₃, hd12.symm, hd23, hd13, ?_,
          extract3 B₂ hB₂P c2_3, extract2 B₁ hB₁P c1_2, extract2 B₃ hB₃P c3_2⟩
        ext x; rw [← hunion123]; simp; tauto
      · omega
      · exact ⟨B₁, B₂, B₃, hd12, hd13, hd23, hunion123,
          extract3 B₁ hB₁P c1_3, extract2 B₂ hB₂P c2_2, extract2 B₃ hB₃P c3_2⟩
      · omega
      · omega
      · omega

/-- All Type `δ` (`R_5 + R_2`) divisors share the same `2`-adic valuation. -/
lemma split5_2_not_lt_factorization_2 {N s s' : ℕ} {A : Finset (ZMod N)}
    (hA7 : A.card = 7) (hs : 1 < s) (hs' : 1 < s')
    (hδ : IsSplit5_2 s A) (hδ' : IsSplit5_2 s' A) :
    ¬ (s.factorization 2 < s'.factorization 2) := by
  intro hlt
  obtain ⟨P_s, Q_s, _, hunion_s, hPs, hQs⟩ := hδ
  obtain ⟨P_s', Q_s', hdisj_s', hunion_s', hPs', hQs'⟩ := hδ'
  let i := s.factorization 2
  let i' := s'.factorization 2
  obtain ⟨-, -, -, hPs_other⟩ := rp_block_prime_pow_congruences hs hPs
  obtain ⟨-, -, hQs_ne, -⟩ := rp_block_prime_pow_congruences hs hQs
  obtain ⟨-, -, -, hPs'_other⟩ := rp_block_prime_pow_congruences hs' hPs'
  obtain ⟨-, hQs'_agree, -, -⟩ := rp_block_prime_pow_congruences hs' hQs'
  have hPs_mod : ∀ a ∈ P_s, ∀ b ∈ P_s, a.val % 2 ^ i = b.val % 2 ^ i :=
    hPs_other 2 (by decide) (by decide)
  have hPs'_mod : ∀ a ∈ P_s', ∀ b ∈ P_s', a.val % 2 ^ i = b.val % 2 ^ i :=
    fun a ha b hb => mod_pow_eq_of_le (by dsimp [i, i']; omega)
      (hPs'_other 2 (by decide) (by decide) a ha b hb)
  have hQs'_mod : ∀ a ∈ Q_s', ∀ b ∈ Q_s', a.val % 2 ^ i = b.val % 2 ^ i :=
    fun a ha b hb => mod_pow_eq_of_le (by dsimp [i, i']; omega) (hQs'_agree a ha b hb)
  have hint_pos : 0 < (P_s ∩ P_s').card := by
    have hu_sub : P_s ∪ P_s' ⊆ A := by
      refine Finset.union_subset ?_ ?_
      · rw [← hunion_s]; exact Finset.subset_union_left
      · rw [← hunion_s']; exact Finset.subset_union_left
    have hu_le : (P_s ∪ P_s').card ≤ 7 := (Finset.card_le_card hu_sub).trans_eq hA7
    have hadd := Finset.card_union_add_card_inter P_s P_s'
    have hc5 : P_s.card = 5 := hPs.2.2.1
    have hc5' : P_s'.card = 5 := hPs'.2.2.1
    omega
  rcases Finset.card_pos.mp hint_pos with ⟨x, hx_int⟩
  rcases Finset.mem_inter.mp hx_int with ⟨hxPs, hxPs'⟩
  rcases Finset.card_eq_two.mp hQs.2.2.1 with ⟨q₁, q₂, hq12_ne, hQs_eq⟩
  have hq₁Qs : q₁ ∈ Q_s := by rw [hQs_eq]; simp
  have hq₂Qs : q₂ ∈ Q_s := by rw [hQs_eq]; simp
  have hq12_mod_ne : q₁.val % 2 ^ i ≠ q₂.val % 2 ^ i := hQs_ne q₁ hq₁Qs q₂ hq₂Qs hq12_ne
  have hq₁A : q₁ ∈ P_s' ∪ Q_s' := by
    rw [hunion_s', ← hunion_s]; exact Finset.mem_union_right _ hq₁Qs
  have hq₂A : q₂ ∈ P_s' ∪ Q_s' := by
    rw [hunion_s', ← hunion_s]; exact Finset.mem_union_right _ hq₂Qs
  rcases Finset.card_eq_two.mp hQs'.2.2.1 with ⟨u₁, u₂, hu12_ne, hQs'_eq⟩
  have hu₁Qs' : u₁ ∈ Q_s' := by rw [hQs'_eq]; simp
  have hu₂Qs' : u₂ ∈ Q_s' := by rw [hQs'_eq]; simp
  have hbridge : ∀ a b : ZMod N,
      a ∈ Q_s → b ∈ Q_s → a ≠ b → a ∈ Q_s' → b ∈ P_s' → a.val % 2 ^ i = b.val % 2 ^ i := by
    intro a b _ _ _ haQ' hbP'
    have hex_p : ∃ p ∈ Q_s', p ≠ a := by
      rw [hQs'_eq] at haQ'
      rcases Finset.mem_insert.mp haQ' with rfl | ha_u2
      · exact ⟨u₂, hu₂Qs', hu12_ne.symm⟩
      · rw [Finset.mem_singleton.mp ha_u2]
        exact ⟨u₁, hu₁Qs', hu12_ne⟩
    rcases hex_p with ⟨p, hpQ', hpa_ne⟩
    have hpb_ne : p ≠ b := fun hpb =>
      Finset.disjoint_left.mp hdisj_s' hbP' (hpb ▸ hpQ')
    have hp_not_Qs : p ∉ Q_s := by
      have hpair : ({a, b} : Finset (ZMod N)) = Q_s := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hzb
          · assumption
          · rwa [Finset.mem_singleton.mp hzb]
        · rw [hQs.2.2.1, Finset.card_pair ‹a ≠ b›]
      rw [← hpair]
      simp [hpa_ne, hpb_ne]
    have hpA : p ∈ P_s ∪ Q_s := by
      rw [hunion_s, ← hunion_s']; exact Finset.mem_union_right _ hpQ'
    have hpPs : p ∈ P_s := by
      rcases Finset.mem_union.mp hpA with hpP | hpQ
      · exact hpP
      · exact False.elim (hp_not_Qs hpQ)
    calc
      a.val % 2 ^ i = p.val % 2 ^ i := hQs'_mod a haQ' p hpQ'
      _ = x.val % 2 ^ i := hPs_mod p hpPs x hxPs
      _ = b.val % 2 ^ i := hPs'_mod x hxPs' b hbP'
  rcases Finset.mem_union.mp hq₁A with hq₁P' | hq₁Q' <;>
  rcases Finset.mem_union.mp hq₂A with hq₂P' | hq₂Q'
  · exact hq12_mod_ne (hPs'_mod q₁ hq₁P' q₂ hq₂P')
  · exact hq12_mod_ne (hbridge q₂ q₁ hq₂Qs hq₁Qs hq12_ne.symm hq₂Q' hq₁P').symm
  · exact hq12_mod_ne (hbridge q₁ q₂ hq₁Qs hq₂Qs hq12_ne hq₁Q' hq₂P')
  · exact hq12_mod_ne (hQs'_mod q₁ hq₁Q' q₂ hq₂Q')

lemma split5_2_factorization_2_eq {N s s' : ℕ} {A : Finset (ZMod N)}
    (hA7 : A.card = 7) (hs : 1 < s) (hs' : 1 < s')
    (hδ : IsSplit5_2 s A) (hδ' : IsSplit5_2 s' A) :
    s.factorization 2 = s'.factorization 2 := by
  have h1 := split5_2_not_lt_factorization_2 hA7 hs hs' hδ hδ'
  have h2 := split5_2_not_lt_factorization_2 hA7 hs' hs hδ' hδ
  omega

/-- All Type `ε` (`R_3 + R_2 + R_2`) divisors share the same `3`-adic valuation. -/
lemma split3_2_2_not_lt_factorization_3 {N s s' : ℕ} {A : Finset (ZMod N)}
    (hs : 1 < s) (hs' : 1 < s')
    (hε : IsSplit3_2_2 s A) (hε' : IsSplit3_2_2 s' A) :
    ¬ (s.factorization 3 < s'.factorization 3) := by
  intro hlt
  obtain ⟨T_s, Q₁, Q₂, hdT1, hdT2, hd12, hunion_s, hTs, hQ1, hQ2⟩ := hε
  obtain ⟨T_s', Q'₁, Q'₂, hdT1', hdT2', hd12', hunion_s', hTs', hQ1', hQ2'⟩ := hε'
  let j := s.factorization 3
  let j' := s'.factorization 3
  let f : ZMod N → ℕ := fun a => a.val % 3 ^ j
  obtain ⟨-, -, hTs_ne, -⟩ := rp_block_prime_pow_congruences hs hTs
  obtain ⟨-, -, -, hQ1_other⟩ := rp_block_prime_pow_congruences hs hQ1
  obtain ⟨-, -, -, hQ2_other⟩ := rp_block_prime_pow_congruences hs hQ2
  obtain ⟨-, hTs'_agree, -, -⟩ := rp_block_prime_pow_congruences hs' hTs'
  obtain ⟨-, -, -, hQ1'_other⟩ := rp_block_prime_pow_congruences hs' hQ1'
  obtain ⟨-, -, -, hQ2'_other⟩ := rp_block_prime_pow_congruences hs' hQ2'
  have hf_Ts_inj : ∀ a ∈ T_s, ∀ b ∈ T_s, a ≠ b → f a ≠ f b := hTs_ne
  have hf_Q1 : ∀ a ∈ Q₁, ∀ b ∈ Q₁, f a = f b := hQ1_other 3 (by decide) (by decide)
  have hf_Q2 : ∀ a ∈ Q₂, ∀ b ∈ Q₂, f a = f b := hQ2_other 3 (by decide) (by decide)
  have hf_Ts' : ∀ a ∈ T_s', ∀ b ∈ T_s', f a = f b :=
    fun a ha b hb => mod_pow_eq_of_le (by dsimp [j, j']; omega) (hTs'_agree a ha b hb)
  have hf_Q1' : ∀ a ∈ Q'₁, ∀ b ∈ Q'₁, f a = f b :=
    fun a ha b hb => mod_pow_eq_of_le (by dsimp [j, j']; omega)
      (hQ1'_other 3 (by decide) (by decide) a ha b hb)
  have hf_Q2' : ∀ a ∈ Q'₂, ∀ b ∈ Q'₂, f a = f b :=
    fun a ha b hb => mod_pow_eq_of_le (by dsimp [j, j']; omega)
      (hQ2'_other 3 (by decide) (by decide) a ha b hb)
  have hint_le1 : ∀ X : Finset (ZMod N),
      (∀ a ∈ X, ∀ b ∈ X, f a = f b) → (T_s ∩ X).card ≤ 1 := by
    intro X hX
    by_contra hgt1
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (T_s ∩ X).card)
    rcases Finset.mem_inter.mp ha with ⟨haT, haX⟩
    rcases Finset.mem_inter.mp hb with ⟨hbT, hbX⟩
    exact hf_Ts_inj a haT b hbT hab (hX a haX b hbX)
  have hc0_le := hint_le1 T_s' hf_Ts'
  have hc1_le := hint_le1 Q'₁ hf_Q1'
  have hc2_le := hint_le1 Q'₂ hf_Q2'
  have hTs_decomp : (T_s ∩ T_s') ∪ (T_s ∩ Q'₁) ∪ (T_s ∩ Q'₂) = T_s := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro ((⟨hx, -⟩ | ⟨hx, -⟩) | ⟨hx, -⟩) <;> exact hx
    · intro hxT
      have hxA : x ∈ T_s' ∪ Q'₁ ∪ Q'₂ := by
        rw [hunion_s', ← hunion_s]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ hxT)
      rcases Finset.mem_union.mp hxA with hx01 | hx2
      · rcases Finset.mem_union.mp hx01 with hx0 | hx1
        · exact Or.inl (Or.inl ⟨hxT, hx0⟩)
        · exact Or.inl (Or.inr ⟨hxT, hx1⟩)
      · exact Or.inr ⟨hxT, hx2⟩
  have hTs_card_le : T_s.card ≤ (T_s ∩ T_s').card + (T_s ∩ Q'₁).card + (T_s ∩ Q'₂).card := by
    calc
      T_s.card = ((T_s ∩ T_s') ∪ (T_s ∩ Q'₁) ∪ (T_s ∩ Q'₂)).card := by rw [hTs_decomp]
      _ ≤ ((T_s ∩ T_s') ∪ (T_s ∩ Q'₁)).card + (T_s ∩ Q'₂).card := Finset.card_union_le _ _
      _ ≤ (T_s ∩ T_s').card + (T_s ∩ Q'₁).card + (T_s ∩ Q'₂).card := by
          have := Finset.card_union_le (T_s ∩ T_s') (T_s ∩ Q'₁)
          omega
  have hTs_3 : T_s.card = 3 := hTs.2.2.1
  rcases Finset.card_eq_one.mp (by omega : (T_s ∩ T_s').card = 1) with ⟨t₀, ht₀_eq⟩
  rcases Finset.card_eq_one.mp (by omega : (T_s ∩ Q'₁).card = 1) with ⟨t₁, ht₁_eq⟩
  rcases Finset.card_eq_one.mp (by omega : (T_s ∩ Q'₂).card = 1) with ⟨t₂, ht₂_eq⟩
  have ht₀_mem : t₀ ∈ T_s ∩ T_s' := by rw [ht₀_eq]; exact Finset.mem_singleton_self _
  have ht₁_mem : t₁ ∈ T_s ∩ Q'₁ := by rw [ht₁_eq]; exact Finset.mem_singleton_self _
  have ht₂_mem : t₂ ∈ T_s ∩ Q'₂ := by rw [ht₂_eq]; exact Finset.mem_singleton_self _
  rcases Finset.mem_inter.mp ht₀_mem with ⟨ht₀T, ht₀T'⟩
  rcases Finset.mem_inter.mp ht₁_mem with ⟨ht₁T, ht₁Q1'⟩
  rcases Finset.mem_inter.mp ht₂_mem with ⟨ht₂T, ht₂Q2'⟩
  have ht10_ne : t₁ ≠ t₀ := fun h => Finset.disjoint_left.mp hdT1' ht₀T' (h ▸ ht₁Q1')
  have ht12_ne : t₁ ≠ t₂ := fun h => Finset.disjoint_left.mp hd12' ht₁Q1' (h.symm ▸ ht₂Q2')
  let c₁ := f t₁
  have hfilt_A_eq_Q1' : A.filter (fun a => f a = c₁) = Q'₁ := by
    ext a
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨haA, hfa⟩
      rw [← hunion_s'] at haA
      rcases Finset.mem_union.mp haA with ha01 | ha2
      · rcases Finset.mem_union.mp ha01 with ha0 | ha1
        · exfalso
          exact hf_Ts_inj t₁ ht₁T t₀ ht₀T ht10_ne (by rw [← hf_Ts' a ha0 t₀ ht₀T', hfa])
        · exact ha1
      · exfalso
        exact hf_Ts_inj t₁ ht₁T t₂ ht₂T ht12_ne (by rw [← hf_Q2' a ha2 t₂ ht₂Q2', hfa])
    · intro ha1
      refine ⟨?_, hf_Q1' a ha1 t₁ ht₁Q1'⟩
      rw [← hunion_s']
      exact Finset.mem_union_left _ (Finset.mem_union_right _ ha1)
  have hA_filt_card2 : (A.filter (fun a => f a = c₁)).card = 2 := by
    rw [hfilt_A_eq_Q1', hQ1'.2.2.1]
  have hTs_filt_eq : T_s.filter (fun a => f a = c₁) = {t₁} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨haT, hfa⟩
      by_contra hne
      exact hf_Ts_inj a haT t₁ ht₁T hne hfa
    · rintro rfl
      exact ⟨ht₁T, rfl⟩
  have pair_filt_even : ∀ Q : Finset (ZMod N),
      Q.card = 2 → (∀ a ∈ Q, ∀ b ∈ Q, f a = f b) →
      (Q.filter (fun a => f a = c₁)).card = 0 ∨ (Q.filter (fun a => f a = c₁)).card = 2 := by
    intro Q hQ2 hQf
    by_cases hne : (Q.filter (fun a => f a = c₁)).Nonempty
    · right
      rcases hne with ⟨a₀, ha₀f⟩
      rcases Finset.mem_filter.mp ha₀f with ⟨ha₀Q, hfa₀⟩
      have heqQ : Q.filter (fun a => f a = c₁) = Q := by
        rw [Finset.filter_eq_self]
        intro a haQ
        rw [hQf a haQ a₀ ha₀Q, hfa₀]
      rw [heqQ, hQ2]
    · left
      rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
  have hdecomp_filt :
      A.filter (fun a => f a = c₁) =
        (T_s.filter (fun a => f a = c₁)) ∪
        (Q₁.filter (fun a => f a = c₁)) ∪
        (Q₂.filter (fun a => f a = c₁)) := by
    rw [← Finset.filter_union, ← Finset.filter_union, hunion_s]
  have hd_f1 : Disjoint (T_s.filter (fun a => f a = c₁)) (Q₁.filter (fun a => f a = c₁)) :=
    Finset.disjoint_filter_filter hdT1
  have hd_f2 :
      Disjoint
        ((T_s.filter (fun a => f a = c₁)) ∪ (Q₁.filter (fun a => f a = c₁)))
        (Q₂.filter (fun a => f a = c₁)) :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_filter_filter hdT2, Finset.disjoint_filter_filter hd12⟩
  have hsum_filt :
      (A.filter (fun a => f a = c₁)).card =
        (T_s.filter (fun a => f a = c₁)).card +
        (Q₁.filter (fun a => f a = c₁)).card +
        (Q₂.filter (fun a => f a = c₁)).card := by
    rw [hdecomp_filt, Finset.card_union_of_disjoint hd_f2, Finset.card_union_of_disjoint hd_f1]
  rw [hA_filt_card2, hTs_filt_eq, Finset.card_singleton] at hsum_filt
  rcases pair_filt_even Q₁ hQ1.2.2.1 hf_Q1 with hq1_0 | hq1_2 <;>
  rcases pair_filt_even Q₂ hQ2.2.2.1 hf_Q2 with hq2_0 | hq2_2 <;>
  omega

lemma split3_2_2_factorization_3_eq {N s s' : ℕ} {A : Finset (ZMod N)}
    (hs : 1 < s) (hs' : 1 < s')
    (hε : IsSplit3_2_2 s A) (hε' : IsSplit3_2_2 s' A) :
    s.factorization 3 = s'.factorization 3 := by
  have h1 := split3_2_2_not_lt_factorization_3 hs hs' hε hε'
  have h2 := split3_2_2_not_lt_factorization_3 hs' hs hε' hε
  omega

/-- Type `δ` (`R_5 + R_2`) and Type `ζ` (`Z_1` or `Z_2`) cannot both occur on the same 7-point set. -/
lemma split5_2_not_templateSplit7 {N s_δ s_ζ : ℕ} {A : Finset (ZMod N)}
    (hs_δ : 1 < s_δ) (hδ : IsSplit5_2 s_δ A) (hζ : IsTemplateSplit7 s_ζ A) :
    False := by
  obtain ⟨P₅, Q₂, _, hunion, hP5, hQ2⟩ := hδ
  obtain ⟨T, hT_cases, hT_blk⟩ := hζ
  let i_δ := s_δ.factorization 2
  let i_ζ := s_ζ.factorization 2
  obtain ⟨-, -, -, hP5_other⟩ := rp_block_prime_pow_congruences hs_δ hP5
  obtain ⟨-, -, hQ2_ne, -⟩ := rp_block_prime_pow_congruences hs_δ hQ2
  obtain ⟨-, hall_ζ, -, -, -, -⟩ :=
    template30_block_prime_pow_congruences hT_blk (by simp : 2 ∈ ({2, 3, 5} : Finset ℕ))
  rcases Finset.card_eq_two.mp hQ2.2.2.1 with ⟨q₁, q₂, hq12_ne, hQ2_eq⟩
  have hq₁Q : q₁ ∈ Q₂ := by rw [hQ2_eq]; simp
  have hq₂Q : q₂ ∈ Q₂ := by rw [hQ2_eq]; simp
  have hq₁A : q₁ ∈ A := by rw [← hunion]; exact Finset.mem_union_right _ hq₁Q
  have hq₂A : q₂ ∈ A := by rw [← hunion]; exact Finset.mem_union_right _ hq₂Q
  have hi_le : i_ζ ≤ i_δ := by
    by_contra hgt
    have hle_sub : i_δ ≤ i_ζ - 1 := by omega
    have heq_mod := mod_pow_eq_of_le hle_sub (hall_ζ q₁ hq₁A q₂ hq₂A)
    exact hQ2_ne q₁ hq₁Q q₂ hq₂Q hq12_ne heq_mod
  have hP5_ne : P₅.Nonempty := Finset.card_pos.mp (by rw [hP5.2.2.1]; decide)
  rcases hP5_ne with ⟨p₀, hp₀⟩
  let c₀ := p₀.val % 2 ^ i_ζ
  have hP5_sub_cls : P₅ ⊆ A.filter (fun a => a.val % 2 ^ i_ζ = c₀) := by
    intro a haP5
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · rw [← hunion]; exact Finset.mem_union_left _ haP5
    · exact mod_pow_eq_of_le hi_le (hP5_other 2 (by decide) (by decide) a haP5 p₀ hp₀)
  have hcard_ge5 : 5 ≤ (A.filter (fun a => a.val % 2 ^ i_ζ = c₀)).card := by
    calc
      5 = P₅.card := hP5.2.2.1.symm
      _ ≤ (A.filter (fun a => a.val % 2 ^ i_ζ = c₀)).card := Finset.card_le_card hP5_sub_cls
  have hcard_le4 := templateZ_class_mod2_le_4 hT_cases hT_blk c₀
  dsimp [i_ζ] at hcard_ge5
  omega

/-- All Type `ζ` divisors share the same `2`-adic valuation. -/
lemma templateSplit7_factorization_2_eq {N s₁ s₂ : ℕ} {A : Finset (ZMod N)}
    (h₁ : IsTemplateSplit7 s₁ A) (h₂ : IsTemplateSplit7 s₂ A) :
    s₁.factorization 2 = s₂.factorization 2 := by
  rcases h₁ with ⟨T₁, hT₁, hB₁⟩
  rcases h₂ with ⟨T₂, hT₂, hB₂⟩
  have hT₁' : T₁ = templateR53 ∨ T₁ = templateZ1 ∨ T₁ = templateZ2 := Or.inr hT₁
  have hT₂' : T₂ = templateR53 ∨ T₂ = templateZ1 ∨ T₂ = templateZ2 := Or.inr hT₂
  exact template30_unique_factorization hB₁ hB₂ hT₁' hT₂' (by simp : 2 ∈ ({2, 3, 5} : Finset ℕ))

/-- **Case `|A| = 7`**: Either an `R_7` divisor anchors `7^e ∈ S_N(A)`, or all divisors lie in
types `δ, ε, ζ` (with `δ` and `ζ` mutually exclusive) and are covered by a fibre set of product
at most `2 · 3 = 6 < 7`. -/
theorem tiles_of_weaklyTiles_card_7 {N : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (hw : WeaklyTiles N A) (hA7 : A.card = 7) :
    Tiles N A := by
  have hA_ne : A.Nonempty := weaklyTiles_nonempty hw
  by_cases hex_r7 : ∃ s ∈ cyclotomicDivisors N A, IsRpBlock 7 s ZMod.val A
  · rcases hex_r7 with ⟨s, hs, hR7⟩
    have hanc7 := prime_pow_mem_cyclotomicDivisors_of_rp_blocks hs {A} (by simp) (by simp) hA_ne
      (fun B hB => by rw [Finset.mem_singleton.mp hB]; exact hR7)
    have hs_pos : 0 < s :=
      Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (Finset.mem_filter.mp hs).1).1 (NeZero.pos N)
    have he1 : 1 ≤ s.factorization 7 :=
      ((by decide : Nat.Prime 7).pow_dvd_iff_le_factorization hs_pos.ne').mp
        (by simpa using hanc7.2.1)
    exact tiles_of_prime_card_and_prime_pow_mem_S (by decide) he1 hA7 hanc7.2.2
  · push Not at hex_r7
    let S := cyclotomicDivisors N A
    have hall_three : ∀ s ∈ S,
        IsSplit5_2 s A ∨ IsSplit3_2_2 s A ∨ IsTemplateSplit7 s A := by
      intro s hs
      rcases classify_partition_card_7 hA7 hs with h7 | hrest
      · exact False.elim (hex_r7 s hs h7)
      · exact hrest
    let S₂ := S.filter (fun s => IsSplit5_2 s A ∨ IsTemplateSplit7 s A)
    let S₃ := S.filter (fun s => IsSplit3_2_2 s A)
    have hS₂_common : ∀ s ∈ S₂, ∀ s' ∈ S₂, s.factorization 2 = s'.factorization 2 := by
      intro s hs s' hs'
      rcases Finset.mem_filter.mp hs with ⟨hsS, h2s⟩
      rcases Finset.mem_filter.mp hs' with ⟨hs'S, h2s'⟩
      have hs_gt1 : 1 < s := (Finset.mem_filter.mp hsS).2.1
      have hs'_gt1 : 1 < s' := (Finset.mem_filter.mp hs'S).2.1
      rcases h2s with hδ | hζ <;> rcases h2s' with hδ' | hζ'
      · exact split5_2_factorization_2_eq hA7 hs_gt1 hs'_gt1 hδ hδ'
      · exact False.elim (split5_2_not_templateSplit7 hs_gt1 hδ hζ')
      · exact False.elim (split5_2_not_templateSplit7 hs'_gt1 hδ' hζ)
      · exact templateSplit7_factorization_2_eq hζ hζ'
    have hS₂_bounds : ∀ s ∈ S₂, 1 ≤ s.factorization 2 ∧ s.factorization 2 ≤ N.factorization 2 := by
      intro s hs
      rcases Finset.mem_filter.mp hs with ⟨hsS, h2s⟩
      have hs_dvd : s ∣ N := (Nat.mem_divisors.mp (Finset.mem_filter.mp hsS).1).1
      have hs_pos : 0 < s := Nat.pos_of_dvd_of_pos hs_dvd (NeZero.pos N)
      have hleN : s.factorization 2 ≤ N.factorization 2 :=
        (Nat.factorization_le_iff_dvd hs_pos.ne' (NeZero.ne N)).mpr hs_dvd 2
      have hge1 : 1 ≤ s.factorization 2 := by
        rcases h2s with hδ | hζ
        · obtain ⟨_, _, -, -, -, hQ2⟩ := hδ
          exact ((by decide : Nat.Prime 2).pow_dvd_iff_le_factorization hs_pos.ne').mp
            (by simpa using hQ2.2.1)
        · rcases hζ with ⟨T, -, hTb⟩
          exact (template30_block_prime_pow_congruences hTb
            (by simp : 2 ∈ ({2, 3, 5} : Finset ℕ))).1
      exact ⟨hge1, hleN⟩
    have hS₃_common : ∀ s ∈ S₃, ∀ s' ∈ S₃, s.factorization 3 = s'.factorization 3 := by
      intro s hs s' hs'
      rcases Finset.mem_filter.mp hs with ⟨hsS, hε⟩
      rcases Finset.mem_filter.mp hs' with ⟨hs'S, hε'⟩
      exact split3_2_2_factorization_3_eq
        (Finset.mem_filter.mp hsS).2.1 (Finset.mem_filter.mp hs'S).2.1 hε hε'
    have hS₃_bounds : ∀ s ∈ S₃, 1 ≤ s.factorization 3 ∧ s.factorization 3 ≤ N.factorization 3 := by
      intro s hs
      rcases Finset.mem_filter.mp hs with ⟨hsS, hε⟩
      have hs_dvd : s ∣ N := (Nat.mem_divisors.mp (Finset.mem_filter.mp hsS).1).1
      have hs_pos : 0 < s := Nat.pos_of_dvd_of_pos hs_dvd (NeZero.pos N)
      have hleN : s.factorization 3 ≤ N.factorization 3 :=
        (Nat.factorization_le_iff_dvd hs_pos.ne' (NeZero.ne N)).mpr hs_dvd 3
      obtain ⟨_, _, _, -, -, -, -, hT3, -, -⟩ := hε
      have hge1 : 1 ≤ s.factorization 3 :=
        ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization hs_pos.ne').mp
          (by simpa using hT3.2.1)
      exact ⟨hge1, hleN⟩
    let J₂ : Finset (ℕ × ℕ) := S₂.image (fun s => (2, s.factorization 2))
    let J₃ : Finset (ℕ × ℕ) := S₃.image (fun s => (3, s.factorization 3))
    let J : Finset (ℕ × ℕ) := J₂ ∪ J₃
    have hJ₂_le1 : J₂.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨s', hs', rfl⟩
      rw [hS₂_common s hs s' hs']
    have hJ₃_le1 : J₃.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨s', hs', rfl⟩
      rw [hS₃_common s hs s' hs']
    have hJ₂_prod : ∏ pe ∈ J₂, pe.1 ≤ 2 := by
      by_cases hne : J₂.Nonempty
      · rcases hne with ⟨x, hx⟩
        have hJ₂_eq : J₂ = {x} :=
          (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hx)
            (by rw [Finset.card_singleton]; exact hJ₂_le1)).symm
        rcases Finset.mem_image.mp hx with ⟨s, -, rfl⟩
        rw [hJ₂_eq, Finset.prod_singleton]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.prod_empty]
        decide
    have hJ₃_prod : ∏ pe ∈ J₃, pe.1 ≤ 3 := by
      by_cases hne : J₃.Nonempty
      · rcases hne with ⟨x, hx⟩
        have hJ₃_eq : J₃ = {x} :=
          (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hx)
            (by rw [Finset.card_singleton]; exact hJ₃_le1)).symm
        rcases Finset.mem_image.mp hx with ⟨s, -, rfl⟩
        rw [hJ₃_eq, Finset.prod_singleton]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.prod_empty]
        decide
    have hdisj_J : Disjoint J₂ J₃ := by
      rw [Finset.disjoint_left]
      intro pe h2 h3
      rcases Finset.mem_image.mp h2 with ⟨_, -, rfl⟩
      rcases Finset.mem_image.mp h3 with ⟨_, -, heq⟩
      have hfst := congrArg Prod.fst heq
      dsimp at hfst
      omega
    have hJ_valid : IsValidFibreSet N J := by
      intro pe hpe
      rcases Finset.mem_union.mp hpe with h2 | h3
      · rcases Finset.mem_image.mp h2 with ⟨s, hs, rfl⟩
        exact ⟨by dsimp; decide, (hS₂_bounds s hs).1, (hS₂_bounds s hs).2⟩
      · rcases Finset.mem_image.mp h3 with ⟨s, hs, rfl⟩
        exact ⟨by dsimp; decide, (hS₃_bounds s hs).1, (hS₃_bounds s hs).2⟩
    have hcov : ∀ s ∈ cyclotomicDivisors N A, ∃ p : ℕ, (p, s.factorization p) ∈ J := by
      intro s hs
      rcases hall_three s hs with hδ | hε | hζ
      · refine ⟨2, Finset.mem_union_left _ ?_⟩
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hs, Or.inl hδ⟩)
      · refine ⟨3, Finset.mem_union_right _ ?_⟩
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hs, hε⟩)
      · refine ⟨2, Finset.mem_union_left _ ?_⟩
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hs, Or.inr hζ⟩)
    have hbound := fibre_cover_card_le hw hJ_valid hcov
    have hJ_prod_le6 : ∏ pe ∈ J, pe.1 ≤ 6 := by
      dsimp [J]
      rw [Finset.prod_union hdisj_J]
      exact Nat.mul_le_mul hJ₂_prod hJ₃_prod
    omega

/-- **Main Cyclic Theorem (`|A| ≤ 7`)**:
Let `N ≥ 1` and let `A ⊆ ZMod N` have `|A| ≤ 7`. If `A` weakly tiles `ZMod N`,
then `A` properly tiles `ZMod N`. -/
theorem tiles_of_weaklyTiles_card_le_7 {N : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (hcard : A.card ≤ 7) (hw : WeaklyTiles N A) :
    Tiles N A := by
  have hpos : 1 ≤ A.card := (weaklyTiles_nonempty hw).card_pos
  have hcases : A.card = 1 ∨ (2 ≤ A.card ∧ A.card ≤ 4) ∨
      A.card = 5 ∨ A.card = 6 ∨ A.card = 7 := by omega
  rcases hcases with h1 | ⟨h2, h4⟩ | h5 | h6 | h7
  · exact tiles_of_card_eq_one h1
  · exact tiles_of_weaklyTiles_card_2_to_4 hw h2 h4
  · exact tiles_of_weaklyTiles_card_5 hw h5
  · exact tiles_of_weaklyTiles_card_6 hw h6
  · exact tiles_of_weaklyTiles_card_7 hw h7


theorem cyclicWeakTilesAtMostSeven_aux : Claim.cyclicWeakTilesAtMostSeven :=
  fun _ _ _ _ hcard hw => tiles_of_weaklyTiles_card_le_7 hcard hw

theorem anchoredWeakTilesCovenMeyerowitz_aux : Claim.anchoredWeakTilesCovenMeyerowitz :=
  fun _ _ _ hw hanc =>
    ⟨satisfiesT1_of_anchored_divisors hw hanc,
     tiles_of_anchored_divisors_and_isPrimePow_card hw hanc⟩

theorem primePowerModulusWeakTiles_aux : Claim.primePowerModulusWeakTiles :=
  fun _ _ hp A hw => tiles_of_weaklyTiles_prime_pow_modulus hp A hw

end TruthMines.Results.WeakTilingSmallIntegerSets
