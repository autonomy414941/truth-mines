module

public import TruthMines.Results.Green52AffineConverse.FreshSuffixes

/-!
# Three-Score Sign-Table Anticoncentration, Closed-Walk Loop Erasure, and Component Parity

Completes the probabilistic and combinatorial core of the auxiliary space construction:
1. Elementary central binomial inequality `((2k).choose k)^2 * (2k + 1) ≤ 4^(2k)` and 1D Bool-sum
   anticoncentration on `m / 2` fresh table entries;
2. Reverse-chronological peeling induction across `112 * m` fresh path vertices proving the
   existence of sign tables `σ : SignTables m b` such that no length-`L` walk with pairwise distinct
   formal parities stays wholly inside `{x : maxScore σ x ≤ 18d}`;
3. Shortest-counterexample loop erasure showing every closed walk inside `{maxScore σ ≤ 18d}` has
   zero formal parity, yielding the component parity bit `q : AuxSpace m b → ZMod 2`.
-/

@[expose] public section

open scoped BigOperators

namespace TruthMines.Results.Green52AffineConverse

private lemma succ_mul_choose (n k : ℕ) :
    (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1) := by
  induction n generalizing k with
  | zero =>
      cases k with
      | zero => simp
      | succ k => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2)]
  | succ n ih =>
      cases k with
      | zero => simp [Nat.choose_one_right]
      | succ k =>
          have hc1 : (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1) :=
            Nat.choose_succ_succ n k
          have hc2 : (n + 2).choose (k + 2) = (n + 1).choose (k + 1) + (n + 1).choose (k + 2) :=
            Nat.choose_succ_succ (n + 1) (k + 1)
          have ih1 := ih k
          have ih2 := ih (k + 1)
          nlinarith

/-- Elementary `ℕ` central binomial upper bound: `((2k).choose k)^2 * (2k + 1) ≤ 4^(2k)`. -/
lemma centralBinom_sq_mul_le (k : ℕ) :
    ((2 * k).choose k) ^ 2 * (2 * k + 1) ≤ 4 ^ (2 * k) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      have h1 : (2 * k + 2) * (2 * k + 1).choose k = (2 * k + 2).choose (k + 1) * (k + 1) :=
        succ_mul_choose (2 * k + 1) k
      have h2 : (2 * k + 1) * (2 * k).choose k = (2 * k + 1).choose (k + 1) * (k + 1) :=
        succ_mul_choose (2 * k) k
      have hsymm : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
        have hsub : 2 * k + 1 - k = k + 1 := by omega
        rw [← hsub]
        exact Nat.choose_symm (by omega : k ≤ 2 * k + 1)
      rw [hsymm] at h2
      have hrec : (2 * (k + 1)).choose (k + 1) * (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := by
        have h1' : 2 * ((k + 1) * (2 * k + 1).choose k) =
            (2 * (k + 1)).choose (k + 1) * (k + 1) := by
          have hrew : 2 * k + 2 = 2 * (k + 1) := by omega
          calc 2 * ((k + 1) * (2 * k + 1).choose k)
              = (2 * k + 2) * (2 * k + 1).choose k := by ring
            _ = (2 * (k + 1)).choose (k + 1) * (k + 1) := by rw [← hrew, h1]
        have h2' : (k + 1) * (2 * k + 1).choose k = (2 * k + 1) * (2 * k).choose k := by
          linarith
        linarith
      have hsq : ((2 * (k + 1)).choose (k + 1)) ^ 2 * (2 * (k + 1) + 1) * (k + 1) ^ 2 ≤
          4 ^ (2 * (k + 1)) * (k + 1) ^ 2 := by
        calc ((2 * (k + 1)).choose (k + 1)) ^ 2 * (2 * (k + 1) + 1) * (k + 1) ^ 2
            = ((2 * (k + 1)).choose (k + 1) * (k + 1)) ^ 2 * (2 * k + 3) := by ring
          _ = (2 * (2 * k + 1) * (2 * k).choose k) ^ 2 * (2 * k + 3) := by rw [hrec]
          _ = (((2 * k).choose k) ^ 2 * (2 * k + 1)) * (4 * (2 * k + 1) * (2 * k + 3)) := by ring
          _ ≤ 4 ^ (2 * k) * (4 * (2 * k + 1) * (2 * k + 3)) := Nat.mul_le_mul_right _ ih
          _ ≤ 4 ^ (2 * k) * (16 * (k + 1) ^ 2) :=
              Nat.mul_le_mul_left _ (by nlinarith)
          _ = 4 ^ (2 * (k + 1)) * (k + 1) ^ 2 := by
              have : 4 ^ (2 * (k + 1)) = 4 ^ (2 * k) * 16 := by
                rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; norm_num
              rw [this]; ring
      exact Nat.le_of_mul_le_mul_right hsq (by positivity)

/-- Single-coordinate anticoncentration bound for `2k` uniform sign bits in an interval of radius `B`. -/
noncomputable def centralStepBound (k B : ℕ) : ℝ :=
  ((2 * B + 1 : ℕ) : ℝ) * (((2 * k).choose k : ℕ) : ℝ) / (2 : ℝ) ^ (2 * k)

lemma centralStepBound_nonneg (k B : ℕ) : 0 ≤ centralStepBound k B := by
  unfold centralStepBound; positivity

lemma centralStepBound_sq_le (k B : ℕ) :
    (centralStepBound k B) ^ 2 ≤ ((2 * B + 1 : ℕ) : ℝ) ^ 2 / ((2 * k + 1 : ℕ) : ℝ) := by
  unfold centralStepBound
  rw [div_pow, mul_pow]
  have hpow4 : ((2 : ℝ) ^ (2 * k)) ^ 2 = (4 : ℝ) ^ (2 * k) := by
    rw [← pow_mul]
    have : (2 : ℝ) ^ (2 * k * 2) = ((2 : ℝ) ^ 2) ^ (2 * k) := by
      rw [← pow_mul]; congr 1; ring
    rw [this]; norm_num
  rw [hpow4]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hbinom : ((((2 * k).choose k : ℕ) : ℝ) ^ 2) * ((2 * k + 1 : ℕ) : ℝ) ≤ (4 : ℝ) ^ (2 * k) := by
    exact_mod_cast centralBinom_sq_mul_le k
  calc ((2 * B + 1 : ℕ) : ℝ) ^ 2 * (((2 * k).choose k : ℕ) : ℝ) ^ 2 * ((2 * k + 1 : ℕ) : ℝ)
      = ((2 * B + 1 : ℕ) : ℝ) ^ 2 *
          ((((2 * k).choose k : ℕ) : ℝ) ^ 2 * ((2 * k + 1 : ℕ) : ℝ)) := by ring
    _ ≤ ((2 * B + 1 : ℕ) : ℝ) ^ 2 * (4 : ℝ) ^ (2 * k) :=
        mul_le_mul_of_nonneg_left hbinom (by positivity)

/-- Uniform Bool-sum anticoncentration: for any `Fintype` `ι` of size `2k`, bits `a : ι → ZMod 2`,
offset `c₀ : ℤ`, and radius `B : ℕ`, the probability under uniform `s : ι → Bool` that
`|c₀ + ∑ i, signedBit (s i) (a i)| ≤ B` is at most `centralStepBound k B`. -/
lemma uprob_signedBit_sum_abs_le {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (hcard : Fintype.card ι = 2 * k) (a : ι → ZMod 2) (c₀ : ℤ) (B : ℕ) :
    uprob (fun s : ι → Bool => |c₀ + ∑ i : ι, signedBit (s i) (a i)| ≤ (B : ℤ)) ≤
      centralStepBound k B := by
  classical
  -- Step 1: Reindex `ι ≃ Fin (2 * k)` and absorb `a i` by flipping `s i` when `a i ≠ 0`.
  let eFin : Fin (2 * k) ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  let flipEquiv : (Fin (2 * k) → Bool) ≃ (ι → Bool) :=
    { toFun := fun f i =>
        let b := f (eFin.symm i)
        if a i = 0 then b else !b
      invFun := fun s j =>
        let b := s (eFin j)
        if a (eFin j) = 0 then b else !b
      left_inv := fun f => by
        funext j
        simp only [Equiv.symm_apply_apply]
        by_cases h0 : a (eFin j) = 0 <;> simp [h0]
      right_inv := fun s => by
        funext i
        simp only [Equiv.apply_symm_apply]
        by_cases h0 : a i = 0 <;> simp [h0] }
  rw [← uprob_equiv flipEquiv]
  have hsum_simp : ∀ f : Fin (2 * k) → Bool,
      (∑ i : ι, signedBit (flipEquiv f i) (a i)) =
        ∑ j : Fin (2 * k), (if f j then (-1 : ℤ) else 1) := by
    intro f
    rw [← Equiv.sum_comp eFin]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [flipEquiv]
    rw [Equiv.symm_apply_apply]
    rcases zmod2_zero_or_one (a (eFin j)) with h0 | h1
    · cases f j <;> simp [h0, signedBit]
    · have h10 : (1 : ZMod 2) ≠ 0 := by decide
      cases f j <;> simp [h1, h10, signedBit]
  simp_rw [hsum_simp]
  -- Step 2: Express `∑ j, (if f j then -1 else 1) = 2 * k - 2 * wt(f)`.
  let wt (f : Fin (2 * k) → Bool) : ℕ :=
    (Finset.univ.filter (fun j : Fin (2 * k) => f j = true)).card
  have hwt_formula : ∀ f : Fin (2 * k) → Bool,
      (∑ j : Fin (2 * k), (if f j then (-1 : ℤ) else 1)) = (2 * k : ℤ) - 2 * (wt f : ℤ) := by
    intro f
    have hsplit :
        (Finset.univ.filter (fun j : Fin (2 * k) => f j = true)).card +
          (Finset.univ.filter (fun j : Fin (2 * k) => ¬ (f j = true))).card = 2 * k := by
      simpa using Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (2 * k)))) (fun j => f j = true)
    have hsum_split :
        (∑ j : Fin (2 * k), (if f j then (-1 : ℤ) else 1)) =
          (∑ j : Fin (2 * k), if f j = true then (-1 : ℤ) else 0) +
          (∑ j : Fin (2 * k), if ¬ (f j = true) then (1 : ℤ) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      cases f j <;> simp
    rw [hsum_split]
    have hs1 : (∑ j : Fin (2 * k), if f j = true then (-1 : ℤ) else 0) = -(wt f : ℤ) := by
      have hneg : (∑ j : Fin (2 * k), if f j = true then (-1 : ℤ) else 0) =
          -(∑ j : Fin (2 * k), if f j = true then (1 : ℤ) else 0) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : f j = true <;> simp [h]
      rw [hneg]; simp [wt]
    have hs2 : (∑ j : Fin (2 * k), if ¬ (f j = true) then (1 : ℤ) else 0) =
        ((Finset.univ.filter (fun j : Fin (2 * k) => ¬ (f j = true))).card : ℤ) := by
      simp
    rw [hs1, hs2]
    have hcast : (wt f : ℤ) +
        ((Finset.univ.filter (fun j : Fin (2 * k) => ¬ (f j = true))).card : ℤ) = (2 * k : ℤ) := by
      exact_mod_cast hsplit
    linarith
  simp_rw [hwt_formula]
  -- Step 3: Each target integer `t ∈ [-B, B]` corresponds to at most one weight `w`, of size `≤ (2k).choose k`.
  have hfiber_wt : ∀ w : ℕ,
      (Finset.univ.filter (fun f : Fin (2 * k) → Bool => wt f = w)).card ≤ (2 * k).choose k := by
    intro w
    by_cases hw : w ≤ 2 * k
    · let toSet (f : Fin (2 * k) → Bool) : Finset (Fin (2 * k)) :=
        Finset.univ.filter (fun j => f j = true)
      have htoSet_inj : Function.Injective toSet := by
        intro f₁ f₂ h
        funext j
        have hmem : j ∈ toSet f₁ ↔ j ∈ toSet f₂ := by rw [h]
        simp only [toSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        cases hf1 : f₁ j <;> cases hf2 : f₂ j
        · rfl
        · exfalso; exact Bool.false_ne_true (hf1 ▸ hmem.mpr hf2)
        · exfalso; exact Bool.false_ne_true (hf2 ▸ hmem.mp hf1)
        · rfl
      let Fw := Finset.univ.filter (fun f : Fin (2 * k) → Bool => wt f = w)
      have hsub : Fw.image toSet ⊆
          Finset.powersetCard w (Finset.univ : Finset (Fin (2 * k))) := by
        intro S hS
        rcases Finset.mem_image.mp hS with ⟨f, hf, rfl⟩
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hf).2⟩
      calc Fw.card = (Fw.image toSet).card := (Finset.card_image_of_injective Fw htoSet_inj).symm
        _ ≤ (Finset.powersetCard w (Finset.univ : Finset (Fin (2 * k)))).card :=
            Finset.card_le_card hsub
        _ = (2 * k).choose w := by simp
        _ ≤ (2 * k).choose k := by
            have hmid := Nat.choose_le_middle w (2 * k)
            rwa [Nat.mul_div_right k (by norm_num : 0 < 2)] at hmid
    · have hempty : Finset.univ.filter (fun f : Fin (2 * k) → Bool => wt f = w) = ∅ := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hfw
        have hle : wt f ≤ 2 * k := (Finset.card_le_univ _).trans_eq (by simp)
        omega
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
  let I : Finset ℤ := Finset.Icc (-(B : ℤ)) (B : ℤ)
  have hI_card : I.card = 2 * B + 1 := by
    rw [Int.card_Icc]
    omega
  have hval_fiber : ∀ t : ℤ,
      (Finset.univ.filter
        (fun f : Fin (2 * k) → Bool => c₀ + ((2 * k : ℤ) - 2 * (wt f : ℤ)) = t)).card ≤
        (2 * k).choose k := by
    intro t
    by_cases hex : ∃ f₀ : Fin (2 * k) → Bool, c₀ + ((2 * k : ℤ) - 2 * (wt f₀ : ℤ)) = t
    · rcases hex with ⟨f₀, hf₀⟩
      have hsub : Finset.univ.filter
          (fun f : Fin (2 * k) → Bool => c₀ + ((2 * k : ℤ) - 2 * (wt f : ℤ)) = t) ⊆
          Finset.univ.filter (fun f : Fin (2 * k) → Bool => wt f = wt f₀) := by
        intro f hf
        have hft := (Finset.mem_filter.mp hf).2
        have hw_eq : wt f = wt f₀ := by omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ f, hw_eq⟩
      exact (Finset.card_le_card hsub).trans (hfiber_wt (wt f₀))
    · push Not at hex
      have hempty : Finset.univ.filter
          (fun f : Fin (2 * k) → Bool => c₀ + ((2 * k : ℤ) - 2 * (wt f : ℤ)) = t) = ∅ := by
        ext f; simp [hex f]
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
  have hHit_card :
      (Finset.univ.filter
        (fun f : Fin (2 * k) → Bool =>
          |c₀ + ((2 * k : ℤ) - 2 * (wt f : ℤ))| ≤ (B : ℤ))).card ≤
        (2 * B + 1) * (2 * k).choose k := by
    have hsub : Finset.univ.filter
        (fun f : Fin (2 * k) → Bool => |c₀ + ((2 * k : ℤ) - 2 * (wt f : ℤ))| ≤ (B : ℤ)) ⊆
        I.biUnion (fun t => Finset.univ.filter
          (fun f : Fin (2 * k) → Bool => c₀ + ((2 * k : ℤ) - 2 * (wt f : ℤ)) = t)) := by
      intro f hf
      have habs := (Finset.mem_filter.mp hf).2
      rcases abs_le.mp habs with ⟨hlo, hhi⟩
      refine Finset.mem_biUnion.mpr ⟨c₀ + ((2 * k : ℤ) - 2 * (wt f : ℤ)), ?_, ?_⟩
      · exact Finset.mem_Icc.mpr ⟨hlo, hhi⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ f, rfl⟩
    calc (Finset.univ.filter _).card
        ≤ (I.biUnion _).card := Finset.card_le_card hsub
      _ ≤ ∑ t ∈ I, (Finset.univ.filter
            (fun f : Fin (2 * k) → Bool => c₀ + ((2 * k : ℤ) - 2 * (wt f : ℤ)) = t)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ I, (2 * k).choose k := Finset.sum_le_sum fun t _ => hval_fiber t
      _ = (2 * B + 1) * (2 * k).choose k := by simp [hI_card]
  rw [uprob_eq_filter_div]
  unfold centralStepBound
  have hdom : (Fintype.card (Fin (2 * k) → Bool) : ℝ) = (2 : ℝ) ^ (2 * k) := by simp
  rw [hdom]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast hHit_card

/-- Fubini conditioning inequality on a finite product space `A × Rest`. -/
lemma uprob_prod_cond_le {A Rest : Type*} [Fintype A] [Fintype Rest]
    (ER : Rest → Prop) (EA : A → Rest → Prop) {p : ℝ} (hp : 0 ≤ p)
    (hcond : ∀ r : Rest, ER r → uprob (fun a : A => EA a r) ≤ p) :
    uprob (fun x : A × Rest => ER x.2 ∧ EA x.1 x.2) ≤ uprob ER * p := by
  classical
  by_cases hA : Fintype.card A = 0
  · have hprod0 : Fintype.card (A × Rest) = 0 := by simp [hA]
    rw [uprob_eq_filter_div, hprod0, Nat.cast_zero, div_zero]
    exact mul_nonneg (uprob_nonneg ER) hp
  by_cases hR : Fintype.card Rest = 0
  · have hprod0 : Fintype.card (A × Rest) = 0 := by simp [hR]
    rw [uprob_eq_filter_div, hprod0, Nat.cast_zero, div_zero]
    exact mul_nonneg (uprob_nonneg ER) hp
  have hA_pos : (0 : ℝ) < (Fintype.card A : ℝ) := by positivity
  have hR_pos : (0 : ℝ) < (Fintype.card Rest : ℝ) := by positivity
  rw [uprob_eq_filter_div, uprob_eq_filter_div, Fintype.card_prod, Nat.cast_mul]
  have hcount :
      ((Finset.univ.filter (fun x : A × Rest => ER x.2 ∧ EA x.1 x.2)).card : ℝ) ≤
        ((Finset.univ.filter ER).card : ℝ) * (p * (Fintype.card A : ℝ)) := by
    have hnat :
        (Finset.univ.filter (fun x : A × Rest => ER x.2 ∧ EA x.1 x.2)).card =
          ∑ r ∈ Finset.univ.filter ER, (Finset.univ.filter (fun a : A => EA a r)).card := by
      calc (Finset.univ.filter (fun x : A × Rest => ER x.2 ∧ EA x.1 x.2)).card
          = ∑ x : A × Rest, (if ER x.2 ∧ EA x.1 x.2 then 1 else 0) := by simp
        _ = ∑ r : Rest, ∑ a : A, (if ER r ∧ EA a r then 1 else 0) := by
              rw [Fintype.sum_prod_type_right]
        _ = ∑ r : Rest, (if ER r then (Finset.univ.filter (fun a : A => EA a r)).card else 0) := by
              congr 1; ext r
              by_cases hr : ER r <;> simp [hr]
        _ = ∑ r ∈ Finset.univ.filter ER, (Finset.univ.filter (fun a : A => EA a r)).card := by
              rw [Finset.sum_filter]
    rw [hnat, Nat.cast_sum]
    calc ∑ r ∈ Finset.univ.filter ER, ((Finset.univ.filter (fun a : A => EA a r)).card : ℝ)
        ≤ ∑ _r ∈ Finset.univ.filter ER, (p * (Fintype.card A : ℝ)) := by
          apply Finset.sum_le_sum
          intro r hr
          have hc := hcond r (Finset.mem_filter.mp hr).2
          rw [uprob_eq_filter_div, div_le_iff₀ hA_pos] at hc
          exact hc
      _ = ((Finset.univ.filter ER).card : ℝ) * (p * (Fintype.card A : ℝ)) := by simp
  calc ((Finset.univ.filter (fun x : A × Rest => ER x.2 ∧ EA x.1 x.2)).card : ℝ) /
          ((Fintype.card A : ℝ) * (Fintype.card Rest : ℝ))
      ≤ (((Finset.univ.filter ER).card : ℝ) * (p * (Fintype.card A : ℝ))) /
          ((Fintype.card A : ℝ) * (Fintype.card Rest : ℝ)) :=
        div_le_div_of_nonneg_right hcount (by positivity)
    _ = (((Finset.univ.filter ER).card : ℝ) / (Fintype.card Rest : ℝ)) * p := by
        field_simp

private lemma uprob_snd_prod {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] (Q : B → Prop) :
    uprob (fun p : A × B => Q p.2) = uprob Q := by
  classical
  rw [uprob_eq_subtype_div, uprob_eq_subtype_div, Fintype.card_prod]
  have e : {p : A × B // Q p.2} ≃ A × {b : B // Q b} :=
    { toFun := fun ⟨⟨a, b⟩, h⟩ => (a, ⟨b, h⟩)
      invFun := fun (a, ⟨b, h⟩) => ⟨(a, b), h⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun (_, ⟨_, _⟩) => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod]
  have hA : (Fintype.card A : ℝ) ≠ 0 := by positivity
  push_cast
  exact mul_div_mul_left _ _ hA

private lemma dyadicM_div2_eq_two_mul_div4 (d : ℕ) :
    dyadicM d / 2 = 2 * (dyadicM d / 4) := by
  have hm64 := dyadicM_div64_mul d
  omega

private lemma uprob_walk_central_subset_le {d : ℕ}
    (T : Fin (dyadicN d) → AuxSpace (dyadicM d) (dyadicB d))
    (w : Fin (dyadicL d) → Fin (dyadicN d))
    (x₀ : AuxSpace (dyadicM d) (dyadicB d)) :
    ∀ (nS : ℕ) (S : Finset (Fin (dyadicL d))),
      S.card = nS →
      (∀ t ∈ S, isFreshVertex T w t) →
      uprob (fun σ : SignTables (dyadicM d) (dyadicB d) =>
        ∀ t ∈ S, maxScore σ (x₀ + stepOffsetMap T (pathVertex w t)) ≤ 18 * d) ≤
        ((centralStepBound (dyadicM d / 4) (18 * d)) ^ 3) ^ nS := by
  intro nS
  induction nS with
  | zero =>
      intro S _ _
      simp only [pow_zero]
      exact uprob_le_one _
  | succ nS ih =>
      intro S hcard hS_fresh
      classical
      let m := dyadicM d
      let b := dyadicB d
      let L := dyadicL d
      let k := m / 4
      let B := 18 * d
      let pStep := (centralStepBound k B) ^ 3
      have hpStep_nn : 0 ≤ pStep := pow_nonneg (centralStepBound_nonneg k B) 3
      let x (t : Fin L) : AuxSpace m b := x₀ + stepOffsetMap T (pathVertex w t)
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      let tMax : Fin L := S.max' hSne
      have htMax_mem : tMax ∈ S := Finset.max'_mem S hSne
      let S' : Finset (Fin L) := S.erase tMax
      have hS'_card : S'.card = nS := by
        have := Finset.card_erase_of_mem htMax_mem
        dsimp [S']
        omega
      have hS'_fresh : ∀ t ∈ S', isFreshVertex T w t :=
        fun t ht => hS_fresh t (Finset.mem_of_mem_erase ht)
      have hS'_lt : ∀ s ∈ S', s.1 < tMax.1 := by
        intro s hs
        have hne : s ≠ tMax := Finset.ne_of_mem_erase hs
        have hle : s ≤ tMax := Finset.le_max' S s (Finset.mem_of_mem_erase hs)
        exact lt_of_le_of_ne hle (fun h => hne (Fin.ext h))
      have htMax_fresh : m / 2 ≤ (Finset.univ.filter (fun i : Fin m => isFreshAt T w tMax i)).card := by
        have hf := hS_fresh tMax htMax_mem
        unfold isFreshVertex at hf
        rwa [card_filter_congr_inst Finset.univ (fun i : Fin m => isFreshAt T w tMax i) _ _]
      obtain ⟨BF, hBF_sub, hBF_card⟩ := Finset.exists_subset_card_eq htMax_fresh
      have hBF_fresh : ∀ i ∈ BF, isFreshAt T w tMax i :=
        fun i hi => (Finset.mem_filter.mp (hBF_sub hi)).2
      have hBF_2k : Fintype.card {i // i ∈ BF} = 2 * k := by
        rw [Fintype.card_coe, hBF_card]
        exact dyadicM_div2_eq_two_mul_div4 d
      let isKey (p : Fin 3 × Fin m × BinaryCube b) : Prop :=
        p.2.1 ∈ BF ∧ p.2.2 = (x tMax p.2.1).2
      let A := Fin 3 → ({i // i ∈ BF} → Bool)
      let Rest := {p : Fin 3 × Fin m × BinaryCube b // ¬ isKey p} → Bool
      let ePeel : (A × Rest) ≃ SignTables m b :=
        { toFun := fun (a, r) j i z =>
            if h : i ∈ BF ∧ z = (x tMax i).2 then a j ⟨i, h.1⟩
            else r ⟨(j, i, z), h⟩
          invFun := fun σ =>
            (fun j i => σ j i.1 (x tMax i.1).2, fun p => σ p.1.1 p.1.2.1 p.1.2.2)
          left_inv := fun (a, r) => by
            apply Prod.ext
            · funext j i
              have hi : i.1 ∈ BF ∧ (x tMax i.1).2 = (x tMax i.1).2 := ⟨i.2, rfl⟩
              simp [hi]
            · funext p
              have hp : ¬ (p.1.2.1 ∈ BF ∧ p.1.2.2 = (x tMax p.1.2.1).2) := p.2
              simp [hp]
          right_inv := fun σ => by
            funext j i z
            by_cases h : i ∈ BF ∧ z = (x tMax i).2
            · rcases h with ⟨hiBF, rfl⟩
              have h' : i ∈ BF ∧ (x tMax i).2 = (x tMax i).2 := ⟨hiBF, rfl⟩
              simp [h']
            · simp [h] }
      let a₀ : A := fun _ _ => false
      have _ : Nonempty A := ⟨a₀⟩
      have hnot_key_earlier : ∀ s ∈ S', ∀ i : Fin m, ¬ (i ∈ BF ∧ (x s i).2 = (x tMax i).2) := by
        intro s hs i ⟨hiBF, hsnd_eq⟩
        have hslt : s.1 < tMax.1 := hS'_lt s hs
        have hfr : blockSuffixLinear T i (pathVertex w tMax) ≠
            blockSuffixLinear T i (pathVertex w s) :=
          hBF_fresh i hiBF s hslt
        have hxs : (x s i).2 = (x₀ i).2 + blockSuffixLinear T i (pathVertex w s) := by
          dsimp [x]; rw [stepOffsetMap_snd_eq_blockSuffix]
        have hxt : (x tMax i).2 = (x₀ i).2 + blockSuffixLinear T i (pathVertex w tMax) := by
          dsimp [x]; rw [stepOffsetMap_snd_eq_blockSuffix]
        rw [hxs, hxt] at hsnd_eq
        exact hfr (add_left_cancel hsnd_eq).symm
      have hscore_indep : ∀ s ∈ S', ∀ (a : A) (r : Rest),
          maxScore (ePeel (a, r)) (x s) = maxScore (ePeel (a₀, r)) (x s) := by
        intro s hs a r
        have haux_eq : ∀ j : Fin 3,
            auxScore (ePeel (a, r)) j (x s) = auxScore (ePeel (a₀, r)) j (x s) := by
          intro j
          unfold auxScore
          refine Finset.sum_congr rfl fun i _ => ?_
          have hnk := hnot_key_earlier s hs i
          dsimp [ePeel]
          simp [hnk]
        unfold maxScore
        rw [haux_eq 0, haux_eq 1, haux_eq 2]
      let ER (r : Rest) : Prop := ∀ s ∈ S', maxScore (ePeel (a₀, r)) (x s) ≤ B
      let EA (a : A) (r : Rest) : Prop :=
        ∀ j : Fin 3, |auxScore (ePeel (a, r)) j (x tMax)| ≤ (B : ℤ)
      have hsub_event : ∀ p : A × Rest,
          (∀ t ∈ S, maxScore (ePeel p) (x t) ≤ B) → ER p.2 ∧ EA p.1 p.2 := by
        rintro ⟨a, r⟩ hall
        refine ⟨?_, ?_⟩
        · intro s hs
          rw [← hscore_indep s hs a r]
          exact hall s (Finset.mem_of_mem_erase hs)
        · intro j
          have hle_nat : (auxScore (ePeel (a, r)) j (x tMax)).natAbs ≤ B :=
            (natAbs_auxScore_le_maxScore _ j _).trans (hall tMax htMax_mem)
          have hcast : ((auxScore (ePeel (a, r)) j (x tMax)).natAbs : ℤ) ≤ (B : ℤ) :=
            Nat.cast_le.mpr hle_nat
          simpa [Int.natCast_natAbs] using hcast
      have hER_prob : uprob ER ≤ pStep ^ nS := by
        have hpull : uprob ER = uprob (fun σ : SignTables m b => ∀ s ∈ S', maxScore σ (x s) ≤ B) := by
          rw [← uprob_equiv ePeel]
          have hcongr : (fun p : A × Rest => ∀ s ∈ S', maxScore (ePeel p) (x s) ≤ B) =
              (fun p : A × Rest => ER p.2) := by
            ext ⟨a, r⟩
            dsimp [ER]
            constructor
            · intro h s hs; rw [← hscore_indep s hs a r]; exact h s hs
            · intro h s hs; rw [hscore_indep s hs a r]; exact h s hs
          rw [hcongr, uprob_snd_prod]
        rw [hpull]
        exact ih S' hS'_card hS'_fresh
      have hEA_cond : ∀ r : Rest, ER r → uprob (fun a : A => EA a r) ≤ pStep := by
        intro r _
        let cBase (j : Fin 3) : ℤ :=
          ∑ i : Fin m,
            if hi : i ∈ BF then 0
            else signedBit (r ⟨(j, i, (x tMax i).2), fun h => hi h.1⟩) ((x tMax i).1 j)
        have hscore_split : ∀ (a : A) (j : Fin 3),
            auxScore (ePeel (a, r)) j (x tMax) =
              cBase j + ∑ i : {i // i ∈ BF}, signedBit (a j i) ((x tMax i.1).1 j) := by
          intro a j
          unfold auxScore
          have h1 : (∑ i : {i // i ∈ BF}, signedBit (a j i) ((x tMax i.1).1 j)) =
              ∑ i : Fin m, if hi : i ∈ BF then signedBit (a j ⟨i, hi⟩) ((x tMax i).1 j) else 0 := by
            let embBF : {i // i ∈ BF} ↪ Fin m := ⟨Subtype.val, Subtype.val_injective⟩
            rw [← Finset.sum_subset (Finset.subset_univ (BF.attach.map embBF))]
            · rw [Finset.sum_map]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp [embBF, i.2]
            · intro i _ hi_not
              have hnotBF : i ∉ BF := fun hi =>
                hi_not (Finset.mem_map.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩)
              simp [hnotBF]
          rw [h1]
          dsimp [cBase]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : i ∈ BF <;> simp [ePeel, hi]
        let Pj (j : Fin 3) (aj : {i // i ∈ BF} → Bool) : Prop :=
          |cBase j + ∑ i : {i // i ∈ BF}, signedBit (aj i) ((x tMax i.1).1 j)| ≤ (B : ℤ)
        have hEA_eq : (fun a : A => EA a r) = (fun a : A => ∀ j : Fin 3, Pj j (a j)) := by
          funext a
          apply propext
          constructor
          · intro h j
            have hj := h j
            rw [hscore_split a j] at hj
            exact hj
          · intro h j
            rw [hscore_split a j]
            exact h j
        rw [hEA_eq, uprob_forall_pi, Fin.prod_univ_three]
        have hbnd : ∀ j : Fin 3, uprob (Pj j) ≤ centralStepBound k B := fun j =>
          uprob_signedBit_sum_abs_le hBF_2k (fun i => (x tMax i.1).1 j) (cBase j) B
        have hc_nn : 0 ≤ centralStepBound k B := centralStepBound_nonneg k B
        have h01 : uprob (Pj 0) * uprob (Pj 1) ≤ centralStepBound k B * centralStepBound k B :=
          mul_le_mul (hbnd 0) (hbnd 1) (uprob_nonneg _) hc_nn
        calc uprob (Pj 0) * uprob (Pj 1) * uprob (Pj 2)
            ≤ (centralStepBound k B * centralStepBound k B) * centralStepBound k B :=
              mul_le_mul h01 (hbnd 2) (uprob_nonneg _) (mul_nonneg hc_nn hc_nn)
          _ = pStep := by dsimp [pStep]; ring
      rw [← uprob_equiv ePeel]
      calc uprob (fun p : A × Rest => ∀ t ∈ S, maxScore (ePeel p) (x t) ≤ B)
          ≤ uprob (fun p : A × Rest => ER p.2 ∧ EA p.1 p.2) := uprob_mono hsub_event
        _ ≤ uprob ER * pStep := uprob_prod_cond_le ER EA hpStep_nn hEA_cond
        _ ≤ pStep ^ nS * pStep := mul_le_mul_of_nonneg_right hER_prob hpStep_nn
        _ = pStep ^ (nS + 1) := (pow_succ pStep nS).symm

/-- Given a good step table `T`, there exist sign tables `σ : SignTables m b` such that no
length-`L` walk with pairwise distinct formal parities stays wholly inside `{maxScore σ ≤ 18d}`. -/
theorem exists_centralWalkFree_signTables (d : ℕ)
    (T : Fin (dyadicN d) → AuxSpace (dyadicM d) (dyadicB d))
    (hT : GoodStepTable d T) :
    ∃ σ : SignTables (dyadicM d) (dyadicB d),
      ∀ (x₀ : AuxSpace (dyadicM d) (dyadicB d)) (w : Fin (dyadicL d) → Fin (dyadicN d)),
        Function.Injective (pathVertex w) →
        ¬ (∀ t : Fin (dyadicL d),
          maxScore σ (x₀ + stepOffsetMap T (pathVertex w t)) ≤ 18 * d) := by
  classical
  let k := dyadicM d / 4
  let Idx := AuxSpace (dyadicM d) (dyadicB d) × (Fin (dyadicL d) → Fin (dyadicN d))
  let Stay (p : Idx) (σ : SignTables (dyadicM d) (dyadicB d)) : Prop :=
    Function.Injective (pathVertex p.2) ∧
      ∀ t : Fin (dyadicL d), maxScore σ (p.1 + stepOffsetMap T (pathVertex p.2 t)) ≤ 18 * d
  have hstep_sq :
      (centralStepBound k (18 * d)) ^ 2 ≤
        (1 / 2 : ℝ) ^ (dyadicEm d - 1 - 2 * dyadicQ d) := by
    have h1 := centralStepBound_sq_le k (18 * d)
    have hnum : ((2 * (18 * d) + 1 : ℕ) : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * dyadicQ d) := by
      have h36_r : ((2 * (18 * d) + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (dyadicQ d) := by
        exact_mod_cast dyadic_central_num d
      calc ((2 * (18 * d) + 1 : ℕ) : ℝ) ^ 2
          ≤ ((2 : ℝ) ^ (dyadicQ d)) ^ 2 := pow_le_pow_left₀ (by positivity) h36_r 2
        _ = (2 : ℝ) ^ (2 * dyadicQ d) := by rw [← pow_mul, Nat.mul_comm]
    have hden : (2 : ℝ) ^ (dyadicEm d - 1) ≤ ((2 * k + 1 : ℕ) : ℝ) := by
      have hdiv2 : dyadicM d / 2 = 2 * k := dyadicM_div2_eq_two_mul_div4 d
      have hm2 := dyadicM_div2_eq_pow d
      have hnat : 2 ^ (dyadicEm d - 1) ≤ 2 * k + 1 := by omega
      exact_mod_cast hnat
    have h2q_le := dyadic_two_Q_le_em_sub1 d
    have hsplit : dyadicEm d - 1 = 2 * dyadicQ d + (dyadicEm d - 1 - 2 * dyadicQ d) := by omega
    calc (centralStepBound k (18 * d)) ^ 2
        ≤ ((2 * (18 * d) + 1 : ℕ) : ℝ) ^ 2 / ((2 * k + 1 : ℕ) : ℝ) := h1
      _ ≤ (2 : ℝ) ^ (2 * dyadicQ d) / (2 : ℝ) ^ (dyadicEm d - 1) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = (2 : ℝ) ^ (2 * dyadicQ d) /
            ((2 : ℝ) ^ (2 * dyadicQ d) * (2 : ℝ) ^ (dyadicEm d - 1 - 2 * dyadicQ d)) := by
          rw [← pow_add, ← hsplit]
      _ = (1 / 2 : ℝ) ^ (dyadicEm d - 1 - 2 * dyadicQ d) := by
          rw [div_mul_eq_div_div, div_self (by positivity), one_div_pow]
  have hStay_prob : ∀ p : Idx,
      uprob (Stay p) ≤
        (1 / 2 : ℝ) ^ (168 * (dyadicEm d - 1 - 2 * dyadicQ d) * dyadicM d) := by
    intro p
    by_cases hinj : Function.Injective (pathVertex p.2)
    · have hfr_card : 112 * dyadicM d ≤
          (Finset.univ.filter (fun t : Fin (dyadicL d) => isFreshVertex T p.2 t)).card := by
        have h3 := hT.2.2 p.2 hinj
        rwa [card_filter_congr_inst Finset.univ (fun t : Fin (dyadicL d) => isFreshVertex T p.2 t) _ _]
      obtain ⟨S₀, hS₀_sub, hS₀_card⟩ := Finset.exists_subset_card_eq hfr_card
      have hS₀_fresh : ∀ t ∈ S₀, isFreshVertex T p.2 t :=
        fun t ht => (Finset.mem_filter.mp (hS₀_sub ht)).2
      have hsub : ∀ σ : SignTables (dyadicM d) (dyadicB d),
          Stay p σ → ∀ t ∈ S₀, maxScore σ (p.1 + stepOffsetMap T (pathVertex p.2 t)) ≤ 18 * d :=
        fun σ hσ t _ => hσ.2 t
      have hpeel :=
        uprob_walk_central_subset_le T p.2 p.1 (112 * dyadicM d) S₀ hS₀_card hS₀_fresh
      have hpow_rew : ((centralStepBound k (18 * d)) ^ 3) ^ (112 * dyadicM d) =
          ((centralStepBound k (18 * d)) ^ 2) ^ (168 * dyadicM d) := by
        rw [← pow_mul, ← pow_mul]
        congr 1; ring
      calc uprob (Stay p)
          ≤ uprob (fun σ =>
              ∀ t ∈ S₀, maxScore σ (p.1 + stepOffsetMap T (pathVertex p.2 t)) ≤ 18 * d) :=
            uprob_mono hsub
        _ ≤ ((centralStepBound k (18 * d)) ^ 2) ^ (168 * dyadicM d) := hpeel.trans_eq hpow_rew
        _ ≤ ((1 / 2 : ℝ) ^ (dyadicEm d - 1 - 2 * dyadicQ d)) ^ (168 * dyadicM d) :=
            pow_le_pow_left₀ (by positivity) hstep_sq (168 * dyadicM d)
        _ = (1 / 2 : ℝ) ^ (168 * (dyadicEm d - 1 - 2 * dyadicQ d) * dyadicM d) := by
            rw [← pow_mul]; congr 1; ring
    · have h0 : uprob (Stay p) = 0 := by
        rw [uprob_eq_filter_div]
        have hempty : Finset.univ.filter (Stay p) = ∅ := by ext σ; simp [Stay, hinj]
        simp [hempty]
      rw [h0]; positivity
  have hcard_Idx :
      (Fintype.card Idx : ℝ) =
        (2 : ℝ) ^ ((136 * dyadicEm d + 512 * dyadicQ d + 3) * dyadicM d) := by
    have hW : Fintype.card (AuxSpace (dyadicM d) (dyadicB d)) =
        2 ^ (dyadicM d * (dyadicB d + 3)) := by
      simp only [AuxSpace, AuxBlock, BinaryCube, Fintype.card_fun, Fintype.card_prod,
        Fintype.card_fin, ZMod.card]
      rw [← pow_add, ← pow_mul]; ring_nf
    have hnat : Fintype.card Idx =
        2 ^ ((136 * dyadicEm d + 512 * dyadicQ d + 3) * dyadicM d) := by
      simp only [Idx, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hW, dyadicN_eq_pow d]
      rw [← pow_mul, ← pow_add, dyadic_central_union_exp d]
    rw [hnat]; norm_num
  have hexp_margin := dyadic_central_margin d
  have hBad_lt : uprob (fun σ : SignTables (dyadicM d) (dyadicB d) => ∃ p : Idx, Stay p σ) < 1 := by
    calc uprob (fun σ : SignTables (dyadicM d) (dyadicB d) => ∃ p : Idx, Stay p σ)
        ≤ ∑ p : Idx, uprob (Stay p) := uprob_exists_le Stay
      _ ≤ ∑ _p : Idx, (1 / 2 : ℝ) ^ (168 * (dyadicEm d - 1 - 2 * dyadicQ d) * dyadicM d) :=
          Finset.sum_le_sum fun p _ => hStay_prob p
      _ = (Fintype.card Idx : ℝ) *
            (1 / 2 : ℝ) ^ (168 * (dyadicEm d - 1 - 2 * dyadicQ d) * dyadicM d) := by simp
      _ ≤ (2 : ℝ) ^ ((136 * dyadicEm d + 512 * dyadicQ d + 3) * dyadicM d) *
            (1 / 2 : ℝ) ^ ((136 * dyadicEm d + 512 * dyadicQ d + 3) * dyadicM d + 4) := by
          rw [hcard_Idx]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact pow_le_pow_of_le_one (by positivity) (by norm_num) hexp_margin
      _ = 1 / 16 := by
          rw [pow_add (1 / 2 : ℝ), ← mul_assoc, ← mul_pow]
          norm_num
      _ < 1 := by norm_num
  obtain ⟨σ, hgood⟩ := exists_not_of_uprob_lt_one hBad_lt
  push Not at hgood
  refine ⟨σ, ?_⟩
  intro x₀ w hwinj hall
  exact hgood (x₀, w) ⟨hwinj, hall⟩

/-- A walk of `K` steps from `x` to `y` in `AuxSpace m b` staying wholly inside `{maxScore σ ≤ 18d}`. -/
def CentralWalk {n m b : ℕ} (d : ℕ) (T : Fin n → AuxSpace m b) (σ : SignTables m b)
    (K : ℕ) (x y : AuxSpace m b) (w : Fin K → Fin n) : Prop :=
  x + stepOffsetMap T (formalParityNat w K) = y ∧
    ∀ t : ℕ, t ≤ K → maxScore σ (x + stepOffsetMap T (formalParityNat w t)) ≤ 18 * d

private lemma formalParityNat_prefix_eq {n K₁ K₂ : ℕ} (hK : K₁ ≤ K₂)
    (w : Fin K₂ → Fin n) :
    let wPre : Fin K₁ → Fin n := fun s => w ⟨s.1, lt_of_lt_of_le s.2 hK⟩
    ∀ t : ℕ, t ≤ K₁ → formalParityNat wPre t = formalParityNat w t := by
  intro wPre t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
      intro ht1
      have htK₁ : t < K₁ := Nat.lt_of_succ_le ht1
      have htK₂ : t < K₂ := lt_of_lt_of_le htK₁ hK
      simp only [formalParityNat, htK₁, htK₂, ↓reduceDIte]
      rw [ih (Nat.le_of_lt htK₁)]

private def eraseSegmentWord {n K : ℕ} (w : Fin K → Fin n) {t₁ t₂ : ℕ}
    (ht : t₁ < t₂) (ht₂ : t₂ ≤ K) : Fin (K - (t₂ - t₁)) → Fin n :=
  fun s =>
    if s.1 < t₁ then
      w ⟨s.1, by omega⟩
    else
      w ⟨s.1 + (t₂ - t₁), by omega⟩

private lemma formalParityNat_eraseSegment_before {n K : ℕ} (w : Fin K → Fin n) {t₁ t₂ : ℕ}
    (ht : t₁ < t₂) (ht₂ : t₂ ≤ K) :
    ∀ s : ℕ, s ≤ t₁ →
      formalParityNat (eraseSegmentWord w ht ht₂) s = formalParityNat w s
  | 0, _ => rfl
  | s + 1, hs1 => by
      have hst₁ : s < t₁ := Nat.lt_of_succ_le hs1
      have hsK' : s < K - (t₂ - t₁) := by omega
      have hsK : s < K := by omega
      simp only [formalParityNat, hsK', hsK, ↓reduceDIte]
      rw [formalParityNat_eraseSegment_before w ht ht₂ s (Nat.le_of_lt hst₁)]
      simp [eraseSegmentWord, hst₁]

private lemma formalParityNat_eraseSegment_after {n K : ℕ} (w : Fin K → Fin n) {t₁ t₂ : ℕ}
    (ht : t₁ < t₂) (ht₂ : t₂ ≤ K)
    (hloop : formalParityNat w t₁ = formalParityNat w t₂) :
    ∀ j : ℕ, j ≤ K - t₂ →
      formalParityNat (eraseSegmentWord w ht ht₂) (t₁ + j) = formalParityNat w (t₂ + j)
  | 0, _ => by
      simp only [Nat.add_zero]
      rw [formalParityNat_eraseSegment_before w ht ht₂ t₁ (le_refl t₁), hloop]
  | j + 1, hj1 => by
      have hj_lt : j < K - t₂ := Nat.lt_of_succ_le hj1
      have h1 : t₁ + j < K - (t₂ - t₁) := by omega
      have h2 : t₂ + j < K := by omega
      have hnot : ¬ (t₁ + j < t₁) := by omega
      rw [← Nat.add_assoc, ← Nat.add_assoc]
      simp only [formalParityNat, h1, h2, ↓reduceDIte]
      rw [formalParityNat_eraseSegment_after w ht ht₂ hloop j (Nat.le_of_lt hj_lt)]
      congr 1
      have hidx : eraseSegmentWord w ht ht₂ ⟨t₁ + j, h1⟩ = w ⟨t₂ + j, h2⟩ := by
        dsimp [eraseSegmentWord]
        simp only [hnot, ↓reduceIte]
        congr 1
        ext; dsimp; omega
      rw [hidx]

private def appendWord {n K₁ K₂ : ℕ} (w₁ : Fin K₁ → Fin n) (w₂ : Fin K₂ → Fin n) :
    Fin (K₁ + K₂) → Fin n :=
  fun s =>
    if hs : s.1 < K₁ then w₁ ⟨s.1, hs⟩
    else w₂ ⟨s.1 - K₁, by have := s.2; omega⟩

private lemma formalParityNat_append_left {n K₁ K₂ : ℕ}
    (w₁ : Fin K₁ → Fin n) (w₂ : Fin K₂ → Fin n) :
    ∀ t : ℕ, t ≤ K₁ → formalParityNat (appendWord w₁ w₂) t = formalParityNat w₁ t
  | 0, _ => rfl
  | t + 1, ht1 => by
      have htK₁ : t < K₁ := Nat.lt_of_succ_le ht1
      have htsum : t < K₁ + K₂ := by omega
      simp only [formalParityNat, htsum, htK₁, ↓reduceDIte]
      rw [formalParityNat_append_left w₁ w₂ t (Nat.le_of_lt htK₁)]
      simp [appendWord, htK₁]

private lemma formalParityNat_append_right {n K₁ K₂ : ℕ}
    (w₁ : Fin K₁ → Fin n) (w₂ : Fin K₂ → Fin n) :
    ∀ j : ℕ, j ≤ K₂ →
      formalParityNat (appendWord w₁ w₂) (K₁ + j) =
        formalParityNat w₁ K₁ + formalParityNat w₂ j
  | 0, _ => by
      simp [formalParityNat, formalParityNat_append_left w₁ w₂ K₁ (le_refl K₁)]
  | j + 1, hj1 => by
      have hjK₂ : j < K₂ := Nat.lt_of_succ_le hj1
      have hsum : K₁ + j < K₁ + K₂ := by omega
      have hnot : ¬ (K₁ + j < K₁) := by omega
      rw [← Nat.add_assoc]
      simp only [formalParityNat, hsum, hjK₂, ↓reduceDIte]
      rw [formalParityNat_append_right w₁ w₂ j (Nat.le_of_lt hjK₂), add_assoc]
      congr 2
      have hidx : appendWord w₁ w₂ ⟨K₁ + j, hsum⟩ = w₂ ⟨j, hjK₂⟩ := by
        dsimp [appendWord]
        simp only [hnot, ↓reduceDIte]
        congr 1; ext; dsimp; omega
      rw [hidx]

private lemma centralWalk_append {n m b d K₁ K₂ : ℕ}
    {T : Fin n → AuxSpace m b} {σ : SignTables m b}
    {x y z : AuxSpace m b} {w₁ : Fin K₁ → Fin n} {w₂ : Fin K₂ → Fin n}
    (hw₁ : CentralWalk d T σ K₁ x y w₁) (hw₂ : CentralWalk d T σ K₂ y z w₂) :
    CentralWalk d T σ (K₁ + K₂) x z (appendWord w₁ w₂) := by
  refine ⟨?_, ?_⟩
  · rw [formalParityNat_append_right w₁ w₂ K₂ (le_refl K₂), map_add, ← add_assoc, hw₁.1, hw₂.1]
  · intro t ht
    by_cases ht1 : t ≤ K₁
    · rw [formalParityNat_append_left w₁ w₂ t ht1]
      exact hw₁.2 t ht1
    · have hj : t - K₁ ≤ K₂ := by omega
      have hsplit : t = K₁ + (t - K₁) := by omega
      rw [hsplit, formalParityNat_append_right w₁ w₂ (t - K₁) hj, map_add, ← add_assoc, hw₁.1]
      exact hw₂.2 (t - K₁) hj

private def revWord {n K : ℕ} (w : Fin K → Fin n) : Fin K → Fin n :=
  fun s => w ⟨K - 1 - s.1, by have := s.2; omega⟩

private lemma formalParityNat_revWord {n K : ℕ} (w : Fin K → Fin n) :
    ∀ j : ℕ, j ≤ K →
      formalParityNat (revWord w) j = formalParityNat w K + formalParityNat w (K - j)
  | 0, _ => by
      simp [formalParityNat, vec_add_self]
  | j + 1, hj1 => by
      have hjK : j < K := Nat.lt_of_succ_le hj1
      have hsub_lt : K - 1 - j < K := by omega
      have hstep_back : formalParityNat w (K - j) =
          formalParityNat w (K - 1 - j) + Pi.single (w ⟨K - 1 - j, hsub_lt⟩) 1 := by
        have hrew : K - j = (K - 1 - j) + 1 := by omega
        conv_lhs => rw [hrew]
        simp [formalParityNat, hsub_lt]
      have hsub_next : K - (j + 1) = K - 1 - j := by omega
      simp only [formalParityNat, hjK, ↓reduceDIte]
      rw [formalParityNat_revWord w j (Nat.le_of_lt hjK), hstep_back, hsub_next]
      dsimp [revWord]
      set a := formalParityNat w K
      set b := formalParityNat w (K - 1 - j)
      set e := (Pi.single (w ⟨K - 1 - j, hsub_lt⟩) (1 : ZMod 2) : BinaryCube n)
      calc (a + (b + e)) + e = (a + b) + (e + e) := by abel
        _ = a + b := by rw [vec_add_self, add_zero]

private lemma centralWalk_rev {n m b d K : ℕ}
    {T : Fin n → AuxSpace m b} {σ : SignTables m b}
    {x y : AuxSpace m b} {w : Fin K → Fin n}
    (hw : CentralWalk d T σ K x y w) :
    CentralWalk d T σ K y x (revWord w) ∧
      formalParityNat (revWord w) K = formalParityNat w K := by
  have hrevK : formalParityNat (revWord w) K = formalParityNat w K := by
    rw [formalParityNat_revWord w K (le_refl K), Nat.sub_self, formalParityNat, add_zero]
  refine ⟨⟨?_, ?_⟩, hrevK⟩
  · rw [hrevK, ← hw.1, add_assoc, vec_add_self, add_zero]
  · intro j hj
    rw [formalParityNat_revWord w j hj, map_add, ← hw.1]
    have hrew : (x + stepOffsetMap T (formalParityNat w K)) +
        (stepOffsetMap T (formalParityNat w K) + stepOffsetMap T (formalParityNat w (K - j))) =
        x + stepOffsetMap T (formalParityNat w (K - j)) := by
      set u := stepOffsetMap T (formalParityNat w K)
      set v := stepOffsetMap T (formalParityNat w (K - j))
      calc (x + u) + (u + v) = x + (u + (u + v)) := by abel
        _ = x + v := by rw [vec_add_cancel_left]
    rw [hrew]
    exact hw.2 (K - j) (Nat.sub_le K j)

/-- Shortest-counterexample loop-erasure theorem: for a good step table `T` and central-walk-free
sign tables `σ`, every closed walk staying wholly inside `{maxScore σ ≤ 18d}` has zero formal parity. -/
theorem closedCentralWalk_formalParity_eq_zero {d : ℕ}
    {T : Fin (dyadicN d) → AuxSpace (dyadicM d) (dyadicB d)}
    {σ : SignTables (dyadicM d) (dyadicB d)}
    (hT : GoodStepTable d T)
    (hσ : ∀ (x₀ : AuxSpace (dyadicM d) (dyadicB d)) (w : Fin (dyadicL d) → Fin (dyadicN d)),
      Function.Injective (pathVertex w) →
      ¬ (∀ t : Fin (dyadicL d),
        maxScore σ (x₀ + stepOffsetMap T (pathVertex w t)) ≤ 18 * d)) :
    ∀ (K : ℕ) (x : AuxSpace (dyadicM d) (dyadicB d)) (w : Fin K → Fin (dyadicN d)),
      CentralWalk d T σ K x x w → formalParityNat w K = 0 := by
  intro K
  induction K using Nat.strong_induction_on with
  | h K ih =>
      intro x w hw
      by_contra hne
      have hK_pos : 0 < K := by
        rcases Nat.eq_zero_or_pos K with rfl | hpos
        · exact False.elim (hne rfl)
        · exact hpos
      have hinj_prefix : ∀ {t₁ t₂ : ℕ}, t₁ < K → t₂ < K →
          formalParityNat w t₁ = formalParityNat w t₂ → t₁ = t₂ := by
        intro t₁ t₂ ht₁ ht₂ heq
        by_contra hne_t
        rcases lt_or_gt_of_ne hne_t with hlt | hgt
        · let K' := K - (t₂ - t₁)
          have hK'_lt : K' < K := by dsimp [K']; omega
          let w' : Fin K' → Fin (dyadicN d) := eraseSegmentWord w hlt (Nat.le_of_lt ht₂)
          have hlast : formalParityNat w' K' = formalParityNat w K := by
            have hK'_eq : K' = t₁ + (K - t₂) := by dsimp [K']; omega
            have hK_eq : K = t₂ + (K - t₂) := by omega
            have hlhs : formalParityNat w' K' = formalParityNat w' (t₁ + (K - t₂)) :=
              congrArg (formalParityNat w') hK'_eq
            have hrhs : formalParityNat w K = formalParityNat w (t₂ + (K - t₂)) :=
              congrArg (formalParityNat w) hK_eq
            rw [hlhs, hrhs]
            exact formalParityNat_eraseSegment_after w hlt (Nat.le_of_lt ht₂) heq (K - t₂)
              (le_refl _)
          have hw' : CentralWalk d T σ K' x x w' := by
            refine ⟨?_, ?_⟩
            · rw [hlast]; exact hw.1
            · intro s hs
              by_cases hs1 : s ≤ t₁
              · rw [formalParityNat_eraseSegment_before w hlt (Nat.le_of_lt ht₂) s hs1]
                exact hw.2 s (by omega)
              · have hj : s - t₁ ≤ K - t₂ := by dsimp [K'] at hs; omega
                have hsplit : s = t₁ + (s - t₁) := by omega
                rw [hsplit, formalParityNat_eraseSegment_after w hlt (Nat.le_of_lt ht₂) heq
                  (s - t₁) hj]
                exact hw.2 (t₂ + (s - t₁)) (by omega)
          exact hne (hlast ▸ ih K' hK'_lt x w' hw')
        · let K' := K - (t₁ - t₂)
          have hK'_lt : K' < K := by dsimp [K']; omega
          let w' : Fin K' → Fin (dyadicN d) := eraseSegmentWord w hgt (Nat.le_of_lt ht₁)
          have hlast : formalParityNat w' K' = formalParityNat w K := by
            have hK'_eq : K' = t₂ + (K - t₁) := by dsimp [K']; omega
            have hK_eq : K = t₁ + (K - t₁) := by omega
            have hlhs : formalParityNat w' K' = formalParityNat w' (t₂ + (K - t₁)) :=
              congrArg (formalParityNat w') hK'_eq
            have hrhs : formalParityNat w K = formalParityNat w (t₁ + (K - t₁)) :=
              congrArg (formalParityNat w) hK_eq
            rw [hlhs, hrhs]
            exact formalParityNat_eraseSegment_after w hgt (Nat.le_of_lt ht₁) heq.symm (K - t₁)
              (le_refl _)
          have hw' : CentralWalk d T σ K' x x w' := by
            refine ⟨?_, ?_⟩
            · rw [hlast]; exact hw.1
            · intro s hs
              by_cases hs1 : s ≤ t₂
              · rw [formalParityNat_eraseSegment_before w hgt (Nat.le_of_lt ht₁) s hs1]
                exact hw.2 s (by omega)
              · have hj : s - t₂ ≤ K - t₁ := by dsimp [K'] at hs; omega
                have hsplit : s = t₂ + (s - t₂) := by omega
                rw [hsplit, formalParityNat_eraseSegment_after w hgt (Nat.le_of_lt ht₁) heq.symm
                  (s - t₂) hj]
                exact hw.2 (t₁ + (s - t₂)) (by omega)
          exact hne (hlast ▸ ih K' hK'_lt x w' hw')
      by_cases hKL : K ≤ dyadicL d
      · have hwt : hammingWeight (formalParityNat w K) ≤ dyadicL d :=
          (hammingWeight_formalParityNat_le w K).trans hKL
        have hstep0 : stepOffsetMap T (formalParityNat w K) = 0 :=
          add_left_cancel (hw.1.trans (add_zero x).symm)
        exact hT.2.1 (formalParityNat w K) hne hwt hstep0
      · have hLK : dyadicL d ≤ K := Nat.le_of_lt (not_le.mp hKL)
        let wPre : Fin (dyadicL d) → Fin (dyadicN d) := fun s => w ⟨s.1, lt_of_lt_of_le s.2 hLK⟩
        have hpre_eq : ∀ t : Fin (dyadicL d), pathVertex wPre t = formalParityNat w t.1 :=
          fun t => formalParityNat_prefix_eq hLK w t.1 (Nat.le_of_lt t.2)
        have hwinj : Function.Injective (pathVertex wPre) := by
          intro t₁ t₂ h
          rw [hpre_eq t₁, hpre_eq t₂] at h
          exact Fin.ext (hinj_prefix (lt_of_lt_of_le t₁.2 hLK) (lt_of_lt_of_le t₂.2 hLK) h)
        have hall : ∀ t : Fin (dyadicL d),
            maxScore σ (x + stepOffsetMap T (pathVertex wPre t)) ≤ 18 * d := by
          intro t
          rw [hpre_eq t]
          exact hw.2 t.1 (Nat.le_of_lt (lt_of_lt_of_le t.2 hLK))
        exact hσ x wPre hwinj hall

/-- Linear edge-parity functional `v ↦ ∑ k, v_k · edgeParityBit n k` on `𝔽₂^n`. -/
def formalEdgeParity (n : ℕ) : BinaryCube n →ₗ[ZMod 2] ZMod 2 where
  toFun v := ∑ k : Fin n, v k * edgeParityBit n k
  map_add' u v := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.mul_sum, mul_assoc]

lemma formalEdgeParity_single (n : ℕ) (k : Fin n) :
    formalEdgeParity n (Pi.single k 1) = edgeParityBit n k := by
  change ∑ j : Fin n, (Pi.single k (1 : ZMod 2) : BinaryCube n) j * edgeParityBit n j = _
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hne; simp [Pi.single_eq_of_ne hne]
  · simp

/-- Existence of the full three-score auxiliary data `(σ, U₀, U₁, q)` on
`AuxSpace (dyadicM d) (dyadicB d)` for every codimension `d : ℕ`. -/
theorem exists_threeScore_parity_data (d : ℕ) :
    ∃ (σ : SignTables (dyadicM d) (dyadicB d))
      (U : Fin 2 → Set (AuxSpace (dyadicM d) (dyadicB d)))
      (q : AuxSpace (dyadicM d) (dyadicB d) → ZMod 2),
      (∀ idx : Fin 2, IsUniversalOn d (U idx)) ∧
      (∀ (idx : Fin 2) (x y : AuxSpace (dyadicM d) (dyadicB d)),
        maxScore σ x ≤ 18 * d → maxScore σ y ≤ 18 * d → x + y ∈ U idx →
        q x + q y = (if idx.1 = 0 then 0 else 1)) := by
  classical
  obtain ⟨T, hT⟩ := exists_goodStepTable d
  obtain ⟨σ, hσ⟩ := exists_centralWalkFree_signTables d T hT
  let n := dyadicN d
  let m := dyadicM d
  let b := dyadicB d
  let Reach (x y : AuxSpace m b) : Prop :=
    ∃ (K : ℕ) (w : Fin K → Fin n), CentralWalk d T σ K x y w
  have hReach_refl : ∀ x : AuxSpace m b, maxScore σ x ≤ 18 * d → Reach x x := by
    intro x hx
    refine ⟨0, Fin.elim0, ?_, ?_⟩
    · simp [formalParityNat]
    · intro t ht
      have ht0 : t = 0 := by omega
      subst ht0
      simpa [formalParityNat] using hx
  have hReach_symm : ∀ {x y : AuxSpace m b}, Reach x y → Reach y x := by
    rintro x y ⟨K, w, hw⟩
    exact ⟨K, revWord w, (centralWalk_rev hw).1⟩
  have hReach_trans : ∀ {x y z : AuxSpace m b}, Reach x y → Reach y z → Reach x z := by
    rintro x y z ⟨K₁, w₁, hw₁⟩ ⟨K₂, w₂, hw₂⟩
    exact ⟨K₁ + K₂, appendWord w₁ w₂, centralWalk_append hw₁ hw₂⟩
  let compSet (x : AuxSpace m b) : Set (AuxSpace m b) := {z | Reach x z}
  let rootOf (S : Set (AuxSpace m b)) : AuxSpace m b :=
    if h : S.Nonempty then h.choose else 0
  have hcomp_eq : ∀ {x y : AuxSpace m b}, Reach x y → compSet x = compSet y := by
    intro x y hxy
    ext z
    exact ⟨fun hxz => hReach_trans (hReach_symm hxy) hxz, fun hyz => hReach_trans hxy hyz⟩
  have hroot_reach : ∀ {x : AuxSpace m b}, maxScore σ x ≤ 18 * d →
      Reach (rootOf (compSet x)) x := by
    intro x hx
    have hne : (compSet x).Nonempty := ⟨x, hReach_refl x hx⟩
    have hmem : rootOf (compSet x) ∈ compSet x := by
      dsimp [rootOf]
      simp only [hne, ↓reduceDIte]
      exact hne.choose_spec
    exact hReach_symm hmem
  let q (x : AuxSpace m b) : ZMod 2 :=
    if hx : maxScore σ x ≤ 18 * d then
      let hrx := hroot_reach hx
      let Kx := hrx.choose
      let wx := hrx.choose_spec.choose
      formalEdgeParity n (formalParityNat wx Kx)
    else 0
  refine ⟨σ, stepSetHalf T, q, hT.1, ?_⟩
  intro idx x y hx hy hxy
  have hex_k : ∃ k : Fin n, T k = x + y ∧ edgeParityBit n k = (if idx.1 = 0 then 0 else 1) := by
    dsimp [stepSetHalf] at hxy
    dsimp only [n] at hxy ⊢
    split_ifs at hxy with h0
    · rcases hxy with ⟨k, hk_lt, hTk⟩
      exact ⟨k, hTk, by simp only [edgeParityBit, hk_lt, h0, ↓reduceIte]⟩
    · rcases hxy with ⟨k, hk_ge, hTk⟩
      have hnot_lt : ¬ (k.1 < dyadicN d / 2) := not_lt.mpr hk_ge
      exact ⟨k, hTk, by simp only [edgeParityBit, hnot_lt, h0, ↓reduceIte]⟩
  rcases hex_k with ⟨k, hTk, hbit⟩
  let wEdge : Fin 1 → Fin n := fun _ => k
  have hwEdge_fp : formalParityNat wEdge 1 = Pi.single k 1 := by
    simp [formalParityNat, wEdge]
  have hwEdge : CentralWalk d T σ 1 x y wEdge := by
    refine ⟨?_, ?_⟩
    · rw [hwEdge_fp, stepOffsetMap_single, hTk, vec_add_cancel_left]
    · intro t ht
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
      · simpa [formalParityNat] using hx
      · rw [hwEdge_fp, stepOffsetMap_single, hTk, vec_add_cancel_left]
        exact hy
  have hxy_reach : Reach x y := ⟨1, wEdge, hwEdge⟩
  have hroot_eq : rootOf (compSet x) = rootOf (compSet y) :=
    congrArg rootOf (hcomp_eq hxy_reach)
  let r := rootOf (compSet x)
  let hrx := hroot_reach hx
  let Kx := hrx.choose
  let wx := hrx.choose_spec.choose
  have hwx : CentralWalk d T σ Kx r x wx := hrx.choose_spec.choose_spec
  let hry := hroot_reach hy
  let Ky := hry.choose
  let wy := hry.choose_spec.choose
  have hwy : CentralWalk d T σ Ky r y wy := by
    dsimp [r]
    rw [hroot_eq]
    exact hry.choose_spec.choose_spec
  have hqx : q x = formalEdgeParity n (formalParityNat wx Kx) := by
    dsimp only [q, hrx, Kx, wx]; simp only [hx, ↓reduceDIte]
  have hqy : q y = formalEdgeParity n (formalParityNat wy Ky) := by
    dsimp only [q, hry, Ky, wy]; simp only [hy, ↓reduceDIte]
  rcases centralWalk_rev hwy with ⟨hwy_rev, hwy_rev_fp⟩
  have hclosed1 : CentralWalk d T σ (Kx + 1) r y (appendWord wx wEdge) :=
    centralWalk_append hwx hwEdge
  have hclosed : CentralWalk d T σ ((Kx + 1) + Ky) r r
      (appendWord (appendWord wx wEdge) (revWord wy)) :=
    centralWalk_append hclosed1 hwy_rev
  have hfp0 : formalParityNat (appendWord (appendWord wx wEdge) (revWord wy)) ((Kx + 1) + Ky) = 0 :=
    closedCentralWalk_formalParity_eq_zero hT hσ ((Kx + 1) + Ky) r _ hclosed
  have hfp_sum :
      formalParityNat (appendWord (appendWord wx wEdge) (revWord wy)) ((Kx + 1) + Ky) =
        (formalParityNat wx Kx + Pi.single k 1) + formalParityNat wy Ky := by
    rw [formalParityNat_append_right _ _ Ky (le_refl Ky),
      formalParityNat_append_right _ _ 1 (le_refl 1), hwEdge_fp, hwy_rev_fp]
  rw [hfp_sum] at hfp0
  have hpar0 : formalEdgeParity n ((formalParityNat wx Kx + Pi.single k 1) + formalParityNat wy Ky) = 0 := by
    rw [hfp0, map_zero]
  rw [map_add, map_add, formalEdgeParity_single, ← hqx, ← hqy, hbit] at hpar0
  set bTarget : ZMod 2 := if idx.1 = 0 then 0 else 1
  calc q x + q y
      = (q x + q y) + (bTarget + bTarget) := by rw [vec_add_self, add_zero]
    _ = ((q x + bTarget) + q y) + bTarget := by abel
    _ = bTarget := by rw [hpar0, zero_add]

end TruthMines.Results.Green52AffineConverse
