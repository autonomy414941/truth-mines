/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Computability.ArithmeticalHierarchy.PostTheorem

/-!
# Shoenfield's Limit Lemma and Friedberg's Jump Inversion Theorem

This module proves two foundational theorems connecting the arithmetical hierarchy,
limit computability, and the Turing jump:

1. **Shoenfield's Limit Lemma** (Shoenfield 1959; Soare Ch. III §3.6, Ch. IV):
   - `shoenfield_limit_lemma`: a predicate `P : ℕ → Prop` is limit-computable
     (`LimitComputable P`, i.e., `∃ g : ℕ → ℕ → Bool, Computable₂ g ∧ ∀ x, ∃ s₀, ∀ s ≥ s₀,
     g s x = true ↔ P x`) if and only if `charPart P ≤ᵀ charPart (emptyJumpSet 1)`.
   - `limitComputable_iff_isDelta0_two`: `LimitComputable P ↔ IsDelta0 2 P`.
   - `limitComputable_iff_turingDegree_le_zeroJump`:
     `LimitComputable P ↔ turingDegree (charPart P) ≤ turingDegreeJump zeroDegree`.
2. **Friedberg's Jump Inversion Theorem** (Friedberg 1957; Soare Ch. VI, Theorem 6.3.1):
   - `relativized_friedberg_jump_inversion`: for any predicates `B, C : ℕ → Prop` with
     `turingJump (charPart B) ≤ᵀ charPart C`, there exists `A : ℕ → Prop` such that
     `charPart B ≤ᵀ charPart A`, `turingJump (charPart A) ≡ᵀ charPart C`, and
     `turingJump (charPart A) ≡ᵀ turingJoin (charPart A) (turingJump (charPart B))`
     (via finite-extension forcing of the jump).
   - `friedberg_jump_inversion`: for any `C : ℕ → Prop` with `∅' ≤_T C`, there exists
     `A : ℕ → Prop` with `A' ≡_T A ⊕ ∅' ≡_T C`.
   - `iterated_jump_inversion`: for every `n : ℕ` and `C : ℕ → Prop` with `∅^{(n)} ≤_T C`,
     there exists `A : ℕ → Prop` with `A^{(n)} ≡_T C` (with `TuringDegree` corollaries).

## References

- R. M. Friedberg, *A criterion for completeness of degrees of unsolvability*,
  J. Symbolic Logic 22 (1957), 159–160.
- J. R. Shoenfield, *On degrees of unsolvability*, Ann. of Math. (2) 69 (1959), 644–653.
- P. Odifreddi, *Classical Recursion Theory*, Vol. I, North-Holland, 1989, Chapters IV–V.
- R. I. Soare, *Turing Computability: Theory and Applications*, Springer, 2016,
  Chapter 3 (§3.6), Chapter 4, and Chapter 6 (Theorem 6.3.1).
-/

@[expose] public section

set_option autoImplicit false

open Encodable Denumerable
open scoped Computability
open TruthMines.Core.Computability.FriedbergMuchnik

namespace TruthMines.Core.Computability.ArithmeticalHierarchy

/-! ### Local `Nat.RecursiveIn` helpers -/

private theorem nat_recursiveIn_of_primrec {O : Set (ℕ →. ℕ)} {f : ℕ → ℕ} (hf : Primrec f) :
    Nat.RecursiveIn O (fun n => Part.some (f n)) :=
  (Primrec.nat_iff.1 hf).recursiveIn

private theorem part_some_bind_eq (a : ℕ) (f : ℕ → Part ℕ) :
    (Part.some a >>= f) = f a := by
  ext y
  change y ∈ (Part.some a).bind f ↔ y ∈ f a
  simp

private theorem part_some_bind_pfun (a : ℕ) (f : ℕ →. ℕ) :
    (Part.some a >>= f) = f a := by
  ext y
  change y ∈ (Part.some a).bind (fun z => f z) ↔ y ∈ f a
  simp

private theorem rfind_zero_dom_iff {f : ℕ →. ℕ} :
    (Nat.rfind (p := fun k => (fun z => decide (z = 0)) <$> f k)).Dom ↔
      ∃ k, 0 ∈ f k ∧ ∀ m < k, (f m).Dom := by
  let p : ℕ →. Bool := fun k => (fun z => decide (z = 0)) <$> f k
  change (Nat.rfind p).Dom ↔ _
  rw [Nat.rfind_dom]
  constructor
  · rintro ⟨k, hk, hlt⟩
    simp only [p, Part.map_eq_map, Part.mem_map_iff, decide_eq_true_eq] at hk
    rcases hk with ⟨z, hz, rfl⟩
    refine ⟨k, hz, fun m hm => ?_⟩
    have hdm : (p m).Dom := hlt hm
    rw [Part.dom_iff_mem] at hdm ⊢
    obtain ⟨b, hb⟩ := hdm
    simp only [p, Part.map_eq_map, Part.mem_map_iff] at hb
    obtain ⟨v, hv, _⟩ := hb
    exact ⟨v, hv⟩
  · rintro ⟨k, hk, hlt⟩
    refine ⟨k, ?_, fun {m} hm => ?_⟩
    · simp only [p, Part.map_eq_map, Part.mem_map_iff, decide_eq_true_eq]
      exact ⟨0, hk, rfl⟩
    · obtain ⟨v, hv⟩ := Part.dom_iff_mem.1 (hlt m hm)
      exact Part.dom_iff_mem.2 ⟨decide (v = 0), by
        simp only [p, Part.map_eq_map, Part.mem_map_iff]
        exact ⟨v, hv, rfl⟩⟩

private theorem primrec_decide_eq {α β : Type*} [Primcodable α] [Primcodable β] [DecidableEq β]
    {f g : α → β} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => decide (f a = g a)) :=
  (Primrec.ite (Primrec.eq.comp hf hg) (Primrec.const true) (Primrec.const false)).of_eq fun a => by
    by_cases h : f a = g a <;> simp [h]

private theorem primrec_bool_and {α : Type*} [Primcodable α]
    {f g : α → Bool} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => f a && g a) :=
  (Primrec.cond hf hg (Primrec.const false)).of_eq fun a => by
    cases f a <;> simp

private theorem primrec_bool_or {α : Type*} [Primcodable α]
    {f g : α → Bool} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => f a || g a) :=
  (Primrec.cond hf (Primrec.const true) hg).of_eq fun a => by
    cases f a <;> simp

/-! ### Shoenfield's Limit Lemma -/

/-- A predicate `P : ℕ → Prop` is limit-computable if there exists a computable approximating
sequence `g : ℕ → ℕ → Bool` such that for every `x`, `g s x` stabilizes to the truth value of
`P x`. -/
def LimitComputable (P : ℕ → Prop) : Prop :=
  ∃ g : ℕ → ℕ → Bool, Computable₂ g ∧ ∀ x, ∃ s₀, ∀ s ≥ s₀, (g s x = true ↔ P x)

theorem limitComputable_iff_decide {P : ℕ → Prop} [DecidablePred P] :
    LimitComputable P ↔
      ∃ g : ℕ → ℕ → Bool, Computable₂ g ∧ ∀ x, ∃ s₀, ∀ s ≥ s₀, g s x = decide (P x) := by
  constructor
  · rintro ⟨g, hg, hlim⟩
    refine ⟨g, hg, fun x => ?_⟩
    obtain ⟨s₀, hs₀⟩ := hlim x
    refine ⟨s₀, fun s hs => ?_⟩
    rw [Bool.eq_iff_iff, hs₀ s hs, decide_eq_true_iff]
  · rintro ⟨g, hg, hlim⟩
    refine ⟨g, hg, fun x => ?_⟩
    obtain ⟨s₀, hs₀⟩ := hlim x
    refine ⟨s₀, fun s hs => ?_⟩
    rw [hs₀ s hs, decide_eq_true_iff]

/-- Stage-`s` finite bitmask approximating `∅' = emptyJumpSet 1` on indices `< e`. -/
def haltingMaskAux (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | e + 1 =>
    if (evalnBitmask s 0 (ofNat OracleCode e) e).isSome
    then setBit (haltingMaskAux s e) e
    else haltingMaskAux s e

/-- Stage-`s` finite bitmask approximating `∅' = emptyJumpSet 1` on indices `< s`. -/
def haltingMask (s : ℕ) : ℕ :=
  haltingMaskAux s s

private theorem primrec₂_haltingMaskAux : Primrec₂ haltingMaskAux := by
  let step : ℕ → ℕ × ℕ → ℕ := fun s r =>
    if (evalnBitmask s 0 (ofNat OracleCode r.1) r.1).isSome
    then setBit r.2 r.1
    else r.2
  have hstep : Primrec₂ step := by
    refine Primrec₂.mk ?_
    have hev : Primrec (fun p : ℕ × ℕ × ℕ =>
        (evalnBitmask p.1 0 (ofNat OracleCode p.2.1) p.2.1).isSome) :=
      Primrec.option_isSome.comp <|
        primrec_evalnBitmask.comp
          ((((Primrec.fst.pair (Primrec.const 0)).pair
            ((Primrec.ofNat OracleCode).comp (Primrec.fst.comp Primrec.snd))).pair
            (Primrec.fst.comp Primrec.snd)))
    exact (Primrec.cond hev
      (primrec₂_setBit.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).of_eq fun _ => by simp [step, Bool.cond_eq_ite]
  have hrec := Primrec.nat_rec (Primrec.const 0) hstep
  refine Primrec₂.mk <| (hrec.comp Primrec.fst Primrec.snd).of_eq fun p => ?_
  induction p.2 with
  | zero => rfl
  | succ e ih =>
    change step p.1 (e, _) = haltingMaskAux p.1 (e + 1)
    rw [ih]
    rfl

theorem primrec_haltingMask : Primrec haltingMask :=
  primrec₂_haltingMaskAux.comp Primrec.id Primrec.id

private theorem testBit_haltingMaskAux_eq_false {s : ℕ} :
    ∀ {e q : ℕ}, e ≤ q → (haltingMaskAux s e).testBit q = false
  | 0, _, _ => by simp [haltingMaskAux]
  | e + 1, q, h => by
    unfold haltingMaskAux
    by_cases hev : (evalnBitmask s 0 (ofNat OracleCode e) e).isSome = true
    · simp only [hev, ↓reduceIte, testBit_setBit]
      have hne : e ≠ q := by omega
      simp only [hne, decide_false, Bool.false_or]
      exact testBit_haltingMaskAux_eq_false (by omega)
    · simp only [hev, Bool.false_eq_true, ↓reduceIte]
      exact testBit_haltingMaskAux_eq_false (by omega)

private theorem testBit_haltingMaskAux_of_lt {s : ℕ} :
    ∀ {e q : ℕ}, q < e →
      ((haltingMaskAux s e).testBit q = true ↔
        (evalnBitmask s 0 (ofNat OracleCode q) q).isSome = true)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | e + 1, q, h => by
    unfold haltingMaskAux
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with hlt | rfl
    · by_cases hev : (evalnBitmask s 0 (ofNat OracleCode e) e).isSome = true
      · simp only [hev, ↓reduceIte, testBit_setBit]
        have hne : e ≠ q := ne_of_gt hlt
        simp [hne, testBit_haltingMaskAux_of_lt hlt]
      · simp only [hev, Bool.false_eq_true, ↓reduceIte]
        exact testBit_haltingMaskAux_of_lt hlt
    · by_cases hev : (evalnBitmask s 0 (ofNat OracleCode q) q).isSome = true
      · simp [hev, testBit_setBit]
      · simp [hev, testBit_haltingMaskAux_eq_false le_rfl]

private theorem prefixMask_false_eq_zero : ∀ k, prefixMask (fun _ => False) k = 0
  | 0 => rfl
  | k + 1 => by
    unfold prefixMask
    simp [prefixMask_false_eq_zero k]

private theorem emptyJumpSet_one_iff_exists_evalnBitmask (q : ℕ) :
    emptyJumpSet 1 q ↔ ∃ s, (evalnBitmask s 0 (ofNat OracleCode q) q).isSome = true := by
  have h := univREIn_iff_exists_evalnBitmask (fun _ => False) q q
  simp only [univREIn, prefixMask_false_eq_zero] at h
  exact h

private theorem haltingMask_converges :
    ∀ k : ℕ, ∃ s₀ ≥ k, ∀ s ≥ s₀, ∀ q < k,
      ((haltingMask s).testBit q = true ↔ emptyJumpSet 1 q)
  | 0 => ⟨0, le_rfl, fun _ _ _ hq => absurd hq (Nat.not_lt_zero _)⟩
  | k + 1 => by
    obtain ⟨s₁, hs₁k, hs₁⟩ := haltingMask_converges k
    by_cases hk : emptyJumpSet 1 k
    · obtain ⟨t, ht⟩ := (emptyJumpSet_one_iff_exists_evalnBitmask k).1 hk
      refine ⟨max (max s₁ (k + 1)) t, le_trans (le_max_right _ _) (le_max_left _ _),
        fun s hs q hq => ?_⟩
      have hs_s1 : s₁ ≤ s := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hs
      have hs_k1 : k + 1 ≤ s := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hs
      have hs_t : t ≤ s := le_trans (le_max_right _ _) hs
      rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hlt | rfl
      · exact hs₁ s hs_s1 q hlt
      · rw [haltingMask, testBit_haltingMaskAux_of_lt (by omega)]
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 ht
        have hym : y ∈ evalnBitmask s 0 (ofNat OracleCode q) q :=
          evalnBitmask_mono hs_t (fun _ _ => rfl) hy
        simp [hk, Option.isSome_iff_exists.2 ⟨y, hym⟩]
    · refine ⟨max s₁ (k + 1), le_max_right _ _, fun s hs q hq => ?_⟩
      have hs_s1 : s₁ ≤ s := le_trans (le_max_left _ _) hs
      have hs_k1 : k + 1 ≤ s := le_trans (le_max_right _ _) hs
      rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hlt | rfl
      · exact hs₁ s hs_s1 q hlt
      · rw [haltingMask, testBit_haltingMaskAux_of_lt (by omega)]
        constructor
        · intro hs_some
          exact absurd ((emptyJumpSet_one_iff_exists_evalnBitmask q).2 ⟨s, hs_some⟩) hk
        · intro h
          exact absurd h hk

/-- **Shoenfield's Limit Lemma (Turing reducibility form)**:
a predicate `P : ℕ → Prop` is limit-computable if and only if `P ≤_T ∅'`. -/
theorem shoenfield_limit_lemma {P : ℕ → Prop} :
    LimitComputable P ↔ charPart P ≤ᵀ charPart (emptyJumpSet 1) := by
  constructor
  · rintro ⟨g, hg, hlim⟩
    -- Show `IsDelta0 2 P` directly, then apply Post's Theorem.
    have hSig : IsSigma0 2 P := by
      have hMat : ComputablePred (fun p : ℕ =>
          ¬ (p.unpair.1.unpair.2 ≤ p.unpair.2) ∨ g p.unpair.2 p.unpair.1.unpair.1 = true) := by
        have hle : ComputablePred (fun p : ℕ => ¬ (p.unpair.1.unpair.2 ≤ p.unpair.2)) :=
          (PrimrecPred.not (Primrec.nat_le.comp
            (Primrec.snd.comp <| Primrec.unpair.comp <| Primrec.fst.comp Primrec.unpair)
            (Primrec.snd.comp Primrec.unpair))).computablePred
        have hge : ComputablePred (fun p : ℕ => g p.unpair.2 p.unpair.1.unpair.1 = true) := by
          refine ComputablePred.computable_iff.2 ⟨fun p => g p.unpair.2 p.unpair.1.unpair.1, ?_, rfl⟩
          exact hg.comp (Primrec.snd.to_comp.comp Primrec.unpair.to_comp)
            (Primrec.fst.to_comp.comp <| Primrec.unpair.to_comp.comp <|
              Primrec.fst.to_comp.comp Primrec.unpair.to_comp)
        exact (IsSigma0.of_computable (n := 0) hle).or (IsSigma0.of_computable (n := 0) hge)
      have hPi : IsPi0 1 (fun q => ∀ s, q.unpair.2 ≤ s → g s q.unpair.1 = true) :=
        ⟨_, hMat, fun q => by
          simp only [Nat.unpair_pair]
          constructor
          · intro h s
            by_cases hle : q.unpair.2 ≤ s
            · exact Or.inr (h s hle)
            · exact Or.inl hle
          · intro h s hle
            exact (h s).resolve_left (not_not.2 hle)⟩
      refine ⟨_, hPi, fun x => ?_⟩
      simp only [Nat.unpair_pair]
      constructor
      · intro hPx
        obtain ⟨s₀, hs₀⟩ := hlim x
        exact ⟨s₀, fun s hs => (hs₀ s hs).2 hPx⟩
      · rintro ⟨s₀, hs₀⟩
        obtain ⟨s₁, hs₁⟩ := hlim x
        exact (hs₁ (max s₀ s₁) (le_max_right _ _)).1 (hs₀ (max s₀ s₁) (le_max_left _ _))
    have hPi : IsPi0 2 P := by
      rw [isPi0_iff_isSigma0_not]
      have hMat : ComputablePred (fun p : ℕ =>
          ¬ (p.unpair.1.unpair.2 ≤ p.unpair.2) ∨ g p.unpair.2 p.unpair.1.unpair.1 = false) := by
        have hle : ComputablePred (fun p : ℕ => ¬ (p.unpair.1.unpair.2 ≤ p.unpair.2)) :=
          (PrimrecPred.not (Primrec.nat_le.comp
            (Primrec.snd.comp <| Primrec.unpair.comp <| Primrec.fst.comp Primrec.unpair)
            (Primrec.snd.comp Primrec.unpair))).computablePred
        have hge : ComputablePred (fun p : ℕ => g p.unpair.2 p.unpair.1.unpair.1 = false) := by
          refine ComputablePred.computable_iff.2 ⟨fun p => !(g p.unpair.2 p.unpair.1.unpair.1), ?_, ?_⟩
          · exact Primrec.not.to_comp.comp <|
              hg.comp (Primrec.snd.to_comp.comp Primrec.unpair.to_comp)
                (Primrec.fst.to_comp.comp <| Primrec.unpair.to_comp.comp <|
                  Primrec.fst.to_comp.comp Primrec.unpair.to_comp)
          · funext p; exact propext (by simp)
        exact (IsSigma0.of_computable (n := 0) hle).or (IsSigma0.of_computable (n := 0) hge)
      have hPi1 : IsPi0 1 (fun q => ∀ s, q.unpair.2 ≤ s → g s q.unpair.1 = false) :=
        ⟨_, hMat, fun q => by
          simp only [Nat.unpair_pair]
          constructor
          · intro h s
            by_cases hle : q.unpair.2 ≤ s
            · exact Or.inr (h s hle)
            · exact Or.inl hle
          · intro h s hle
            exact (h s).resolve_left (not_not.2 hle)⟩
      refine ⟨_, hPi1, fun x => ?_⟩
      simp only [Nat.unpair_pair]
      constructor
      · intro hnPx
        obtain ⟨s₀, hs₀⟩ := hlim x
        refine ⟨s₀, fun s hs => Bool.eq_false_iff.2 fun ht => hnPx ((hs₀ s hs).1 ht)⟩
      · rintro ⟨s₀, hs₀⟩ hPx
        obtain ⟨s₁, hs₁⟩ := hlim x
        have h1 := (hs₁ (max s₀ s₁) (le_max_right _ _)).2 hPx
        have h2 := hs₀ (max s₀ s₁) (le_max_left _ _)
        rw [h1] at h2
        exact Bool.noConfusion h2
    exact (post_delta0_iff_turingReducible 1 P).1 ⟨hSig, hPi⟩
  · intro hRed
    obtain ⟨c, hc⟩ := turingReducible_iff_exists_code.1 hRed
    let g : ℕ → ℕ → Bool := fun s x => decide (evalnBitmask s (haltingMask s) c x = some 1)
    have hg : Primrec₂ g :=
      Primrec₂.mk <| primrec_decide_eq
        (primrec_evalnBitmask.comp
          (((Primrec.fst.pair (primrec_haltingMask.comp Primrec.fst)).pair (Primrec.const c)).pair
            Primrec.snd))
        (Primrec.const (some 1))
    refine ⟨g, hg.to_comp, fun x => ?_⟩
    by_cases hPx : P x
    · have h1 : 1 ∈ evalOracle (charPart (emptyJumpSet 1)) c x := by
        rw [hc]; exact one_mem_charPart hPx
      obtain ⟨k, mask, hagree, hmem⟩ := evalOracle_charPart_iff_exists_evalnBitmask.1 h1
      obtain ⟨s₀, hs₀k, hs₀⟩ := haltingMask_converges k
      refine ⟨s₀, fun s hs => ?_⟩
      have hmem' : 1 ∈ evalnBitmask s (haltingMask s) c x :=
        evalnBitmask_mono (le_trans hs₀k hs) (fun q hq => by
          rw [Bool.eq_iff_iff, hagree q hq, hs₀ s hs q hq]) hmem
      have heq : evalnBitmask s (haltingMask s) c x = some 1 := hmem'
      simp [g, heq, hPx]
    · have h0 : 0 ∈ evalOracle (charPart (emptyJumpSet 1)) c x := by
        rw [hc]; exact zero_mem_charPart hPx
      obtain ⟨k, mask, hagree, hmem⟩ := evalOracle_charPart_iff_exists_evalnBitmask.1 h0
      obtain ⟨s₀, hs₀k, hs₀⟩ := haltingMask_converges k
      refine ⟨s₀, fun s hs => ?_⟩
      have hmem' : 0 ∈ evalnBitmask s (haltingMask s) c x :=
        evalnBitmask_mono (le_trans hs₀k hs) (fun q hq => by
          rw [Bool.eq_iff_iff, hagree q hq, hs₀ s hs q hq]) hmem
      have heq : evalnBitmask s (haltingMask s) c x = some 0 := hmem'
      simp [g, heq, hPx]

/-- **Shoenfield's Limit Lemma (Arithmetical Hierarchy form)**:
a predicate `P : ℕ → Prop` is limit-computable if and only if `P ∈ Δ⁰_2`. -/
theorem limitComputable_iff_isDelta0_two {P : ℕ → Prop} :
    LimitComputable P ↔ IsDelta0 2 P :=
  shoenfield_limit_lemma.trans (post_delta0_iff_turingReducible 1 P).symm

/-- **Shoenfield's Limit Lemma (Turing Degree form)**:
a predicate `P : ℕ → Prop` is limit-computable if and only if `deg(P) ≤ 0'`. -/
theorem limitComputable_iff_turingDegree_le_zeroJump {P : ℕ → Prop} :
    LimitComputable P ↔ turingDegree (charPart P) ≤ turingDegreeJump zeroDegree := by
  rw [shoenfield_limit_lemma, ← turingDegree_le_iff]
  have h1 : turingDegree (charPart (emptyJumpSet 1)) = turingDegreeJump zeroDegree := by
    simpa using turingDegree_charPart_emptyJumpSet 1
  rw [h1]

/-! ### Friedberg's Jump Inversion Theorem (finite-extension forcing) -/

private theorem setBit_lt_two_pow_succ {mask n : ℕ} (hm : mask < 2 ^ n) :
    setBit mask n < 2 ^ (n + 1) := by
  have htb : mask.testBit n = false := Nat.testBit_lt_two_pow hm
  unfold setBit
  simp only [htb, Bool.false_eq_true, ↓reduceIte]
  rw [pow_succ]
  omega

private theorem prefixMask_lt_two_pow (P : ℕ → Prop) : ∀ k, prefixMask P k < 2 ^ k
  | 0 => by simp [prefixMask]
  | k + 1 => by
    unfold prefixMask
    have ih := prefixMask_lt_two_pow P k
    split_ifs
    · exact setBit_lt_two_pow_succ ih
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (Nat.le_succ k))

/-- Primitive recursive check that two bitmasks agree at all positions `< k`. -/
private def bitsAgreeBelow (mask₁ mask₂ : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => bitsAgreeBelow mask₁ mask₂ k && (mask₁.testBit k == mask₂.testBit k)

private theorem bitsAgreeBelow_eq_true_iff (mask₁ mask₂ : ℕ) :
    ∀ k, bitsAgreeBelow mask₁ mask₂ k = true ↔ ∀ q < k, mask₁.testBit q = mask₂.testBit q
  | 0 => by simp [bitsAgreeBelow]
  | k + 1 => by
    simp only [bitsAgreeBelow, Bool.and_eq_true, beq_iff_eq, bitsAgreeBelow_eq_true_iff mask₁ mask₂ k]
    constructor
    · rintro ⟨h1, h2⟩ q hq
      rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hlt | rfl
      · exact h1 q hlt
      · exact h2
    · intro h
      exact ⟨fun q hq => h q (Nat.lt_succ_of_lt hq), h k (Nat.lt_succ_self k)⟩

private theorem primrec_bitsAgreeBelow :
    Primrec (fun p : (ℕ × ℕ) × ℕ => bitsAgreeBelow p.1.1 p.1.2 p.2) := by
  let step : (ℕ × ℕ) → ℕ × Bool → Bool := fun m r =>
    r.2 && (m.1.testBit r.1 == m.2.testBit r.1)
  have hstep : Primrec₂ step := by
    refine Primrec₂.mk ?_
    have heq : Primrec (fun p : (ℕ × ℕ) × (ℕ × Bool) =>
        decide (p.1.1.testBit p.2.1 = p.1.2.testBit p.2.1)) :=
      primrec_decide_eq
        (primrec₂_testBit.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
        (primrec₂_testBit.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
    exact (primrec_bool_and (Primrec.snd.comp Primrec.snd) heq).of_eq fun p => by
      simp [step, beq_eq_decide]
  have hrec := Primrec.nat_rec (Primrec.const true) hstep
  refine (hrec.comp Primrec.fst Primrec.snd).of_eq fun p => ?_
  induction p.2 with
  | zero => rfl
  | succ k ih =>
    change step p.1 (k, _) = bitsAgreeBelow p.1.1 p.1.2 (k + 1)
    rw [ih]
    rfl

/-- Primitive recursive check that all even positions `< k` of `mask` agree with `pmB` at `q / 2`. -/
private def evenBitsAgreeBelow (mask pmB : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    evenBitsAgreeBelow mask pmB k &&
      (decide (k % 2 ≠ 0) || (mask.testBit k == pmB.testBit (k / 2)))

private theorem evenBitsAgreeBelow_eq_true_iff (mask pmB : ℕ) :
    ∀ k, evenBitsAgreeBelow mask pmB k = true ↔
      ∀ q < k, q % 2 = 0 → mask.testBit q = pmB.testBit (q / 2)
  | 0 => by simp [evenBitsAgreeBelow]
  | k + 1 => by
    simp only [evenBitsAgreeBelow, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      beq_iff_eq, evenBitsAgreeBelow_eq_true_iff mask pmB k]
    constructor
    · rintro ⟨h1, h2⟩ q hq hmod
      rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hlt | rfl
      · exact h1 q hlt hmod
      · exact h2.resolve_left (not_not.2 hmod)
    · intro h
      refine ⟨fun q hq hmod => h q (Nat.lt_succ_of_lt hq) hmod, ?_⟩
      by_cases hmod : k % 2 = 0
      · exact Or.inr (h k (Nat.lt_succ_self k) hmod)
      · exact Or.inl hmod

private theorem primrec_evenBitsAgreeBelow :
    Primrec (fun p : (ℕ × ℕ) × ℕ => evenBitsAgreeBelow p.1.1 p.1.2 p.2) := by
  let step : (ℕ × ℕ) → ℕ × Bool → Bool := fun m r =>
    r.2 && (decide (r.1 % 2 ≠ 0) || (m.1.testBit r.1 == m.2.testBit (r.1 / 2)))
  have hstep : Primrec₂ step := by
    refine Primrec₂.mk ?_
    have hodd : Primrec (fun p : (ℕ × ℕ) × (ℕ × Bool) => decide (p.2.1 % 2 ≠ 0)) :=
      (Primrec.not.comp <| primrec_decide_eq
        (Primrec.nat_mod.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 2))
        (Primrec.const 0)).of_eq fun p => by
        by_cases h : p.2.1 % 2 = 0 <;> simp [h]
    have heq : Primrec (fun p : (ℕ × ℕ) × (ℕ × Bool) =>
        decide (p.1.1.testBit p.2.1 = p.1.2.testBit (p.2.1 / 2))) :=
      primrec_decide_eq
        (primrec₂_testBit.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
        (primrec₂_testBit.comp (Primrec.snd.comp Primrec.fst)
          (Primrec.nat_div.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 2)))
    exact (primrec_bool_and (Primrec.snd.comp Primrec.snd) (primrec_bool_or hodd heq)).of_eq fun p => by
      simp [step, beq_eq_decide]
  have hrec := Primrec.nat_rec (Primrec.const true) hstep
  refine (hrec.comp Primrec.fst Primrec.snd).of_eq fun p => ?_
  induction p.2 with
  | zero => rfl
  | succ k ih =>
    change step p.1 (k, _) = evenBitsAgreeBelow p.1.1 p.1.2 (k + 1)
    rw [ih]
    rfl

/-- Primitive recursive verifier for a valid forcing extension `(len', mask')` of `(len, mask)`
forcing `Φ_e^A(e) ↓` while agreeing with `B` (encoded in `pmB`) on all even positions `< len'`. -/
private def validForceExt (pmB p w : ℕ) : Bool :=
  let len := p.unpair.1.unpair.1
  let mask := p.unpair.1.unpair.2
  let e := p.unpair.2
  let len' := w.unpair.1
  let mask' := w.unpair.2
  decide (len ≤ len') &&
  decide (mask' < 2 ^ len') &&
  bitsAgreeBelow mask' mask len &&
  evenBitsAgreeBelow mask' pmB len' &&
  (evalnBitmask len' mask' (ofNat OracleCode e) e).isSome

private theorem primrec_validForceExt :
    Primrec (fun q : (ℕ × ℕ) × ℕ => validForceExt q.1.1 q.1.2 q.2) := by
  let hpmB : Primrec (fun q : (ℕ × ℕ) × ℕ => q.1.1) := Primrec.fst.comp Primrec.fst
  let hp : Primrec (fun q : (ℕ × ℕ) × ℕ => q.1.2) := Primrec.snd.comp Primrec.fst
  let hw : Primrec (fun q : (ℕ × ℕ) × ℕ => q.2) := Primrec.snd
  let hlen : Primrec (fun q : (ℕ × ℕ) × ℕ => q.1.2.unpair.1.unpair.1) :=
    Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.fst.comp <| Primrec.unpair.comp hp
  let hmask : Primrec (fun q : (ℕ × ℕ) × ℕ => q.1.2.unpair.1.unpair.2) :=
    Primrec.snd.comp <| Primrec.unpair.comp <| Primrec.fst.comp <| Primrec.unpair.comp hp
  let he : Primrec (fun q : (ℕ × ℕ) × ℕ => q.1.2.unpair.2) :=
    Primrec.snd.comp <| Primrec.unpair.comp hp
  let hlen' : Primrec (fun q : (ℕ × ℕ) × ℕ => q.2.unpair.1) :=
    Primrec.fst.comp <| Primrec.unpair.comp hw
  let hmask' : Primrec (fun q : (ℕ × ℕ) × ℕ => q.2.unpair.2) :=
    Primrec.snd.comp <| Primrec.unpair.comp hw
  have h1 : Primrec (fun q : (ℕ × ℕ) × ℕ => decide (q.1.2.unpair.1.unpair.1 ≤ q.2.unpair.1)) :=
    (Primrec.nat_le.comp hlen hlen').decide
  have h2 : Primrec (fun q : (ℕ × ℕ) × ℕ => decide (q.2.unpair.2 < 2 ^ q.2.unpair.1)) :=
    (Primrec.nat_lt.comp hmask' (primrec₂_nat_pow.comp (Primrec.const 2) hlen')).decide
  have h3 : Primrec (fun q : (ℕ × ℕ) × ℕ =>
      bitsAgreeBelow q.2.unpair.2 q.1.2.unpair.1.unpair.2 q.1.2.unpair.1.unpair.1) :=
    primrec_bitsAgreeBelow.comp ((hmask'.pair hmask).pair hlen)
  have h4 : Primrec (fun q : (ℕ × ℕ) × ℕ =>
      evenBitsAgreeBelow q.2.unpair.2 q.1.1 q.2.unpair.1) :=
    primrec_evenBitsAgreeBelow.comp ((hmask'.pair hpmB).pair hlen')
  have h5 : Primrec (fun q : (ℕ × ℕ) × ℕ =>
      (evalnBitmask q.2.unpair.1 q.2.unpair.2 (ofNat OracleCode q.1.2.unpair.2) q.1.2.unpair.2).isSome) :=
    Primrec.option_isSome.comp <|
      primrec_evalnBitmask.comp
        (((hlen'.pair hmask').pair ((Primrec.ofNat OracleCode).comp he)).pair he)
  exact primrec_bool_and (primrec_bool_and (primrec_bool_and (primrec_bool_and h1 h2) h3) h4) h5

/-- Predicate asserting that finite binary string `p.unpair.1 = (len, mask)` can be extended
consistently with `B` on even bits to force `Φ_e^A(e) ↓` (where `e = p.unpair.2`). -/
private def CanForce (B : ℕ → Prop) (p : ℕ) : Prop :=
  ∃ w : ℕ, validForceExt (prefixMask B w.unpair.1) p w = true

private theorem validForceExt_iff (B : ℕ → Prop) (p w : ℕ) :
    validForceExt (prefixMask B w.unpair.1) p w = true ↔
      p.unpair.1.unpair.1 ≤ w.unpair.1 ∧
      w.unpair.2 < 2 ^ w.unpair.1 ∧
      (∀ q < p.unpair.1.unpair.1, w.unpair.2.testBit q = p.unpair.1.unpair.2.testBit q) ∧
      (∀ q < w.unpair.1, q % 2 = 0 → (w.unpair.2.testBit q = true ↔ B (q / 2))) ∧
      (evalnBitmask w.unpair.1 w.unpair.2 (ofNat OracleCode p.unpair.2) p.unpair.2).isSome = true := by
  unfold validForceExt
  simp only [Bool.and_eq_true, decide_eq_true_eq, bitsAgreeBelow_eq_true_iff,
    evenBitsAgreeBelow_eq_true_iff]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    refine ⟨h1, h2, h3, fun q hq hmod => ?_, h5⟩
    rw [h4 q hq hmod, testBit_prefixMask B (by omega)]
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨⟨⟨⟨h1, h2⟩, h3⟩, fun q hq hmod => ?_⟩, h5⟩
    rw [Bool.eq_iff_iff, h4 q hq hmod, testBit_prefixMask B (by omega)]

private theorem findForce_recursiveIn (B : ℕ → Prop) :
    Nat.RecursiveIn {charPart B} (fun p =>
      Nat.rfind fun w => (fun z => decide (z = 0)) <$>
        Part.some (if validForceExt (prefixMask B w.unpair.1) p w then 0 else 1)) := by
  have hpm : Nat.RecursiveIn {charPart B} (fun r => Part.some (prefixMask B r.unpair.2.unpair.1)) :=
    ((RecursiveIn.iff_nat.1 (prefixMask_turingReducible B)).comp
      (nat_recursiveIn_of_primrec
        (Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.snd.comp Primrec.unpair))).of_eq
      fun r => part_some_bind_eq _ _
  have hcomb : Primrec (fun q : ℕ =>
      if validForceExt q.unpair.2 q.unpair.1.unpair.1 q.unpair.1.unpair.2 then 0 else 1) :=
    (Primrec.cond
      (primrec_validForceExt.comp
        (((Primrec.snd.comp Primrec.unpair).pair
            (Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.fst.comp Primrec.unpair)).pair
          (Primrec.snd.comp <| Primrec.unpair.comp <| Primrec.fst.comp Primrec.unpair)))
      (Primrec.const 0) (Primrec.const 1)).of_eq fun _ => by simp [Bool.cond_eq_ite]
  have hid : Nat.RecursiveIn {charPart B} (fun r => Part.some r) :=
    nat_recursiveIn_of_primrec Primrec.id
  have hflag : Nat.RecursiveIn {charPart B} (fun r =>
      Part.some (if validForceExt (prefixMask B r.unpair.2.unpair.1) r.unpair.1 r.unpair.2
        then 0 else 1)) := by
    refine ((nat_recursiveIn_of_primrec hcomb).comp (hid.pair hpm)).of_eq fun r => ?_
    ext y
    change y ∈ (Nat.pair <$> Part.some r <*> Part.some (prefixMask B r.unpair.2.unpair.1)).bind _ ↔ _
    simp [Seq.seq, Part.map_eq_map]
  exact (Nat.RecursiveIn.rfind hflag).of_eq fun p => by simp

private theorem rePredIn_canForce (B : ℕ → Prop) : REPredIn (charPart B) (CanForce B) := by
  refine ⟨_, RecursiveIn.iff_nat.2 (findForce_recursiveIn B), fun p => ?_⟩
  rw [CanForce, rfind_zero_dom_iff (f := fun w =>
    Part.some (if validForceExt (prefixMask B w.unpair.1) p w then 0 else 1))]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w, by simp [hw], fun _ _ => trivial⟩
  · rintro ⟨w, hw, _⟩
    simp only [Part.mem_some_iff] at hw
    by_cases hv : validForceExt (prefixMask B w.unpair.1) p w = true
    · exact ⟨w, hv⟩
    · simp [hv] at hw

private theorem charPart_canForce_turingReducible (B : ℕ → Prop) :
    charPart (CanForce B) ≤ᵀ turingJump (charPart B) :=
  manyOneReducible_imp_charPart_turingReducible (rePredIn_iff_manyOne_jumpSet.1 (rePredIn_canForce B))

/-- Single forcing step: if `CanForce B p`, extend to the least valid forcing string `Nat.find h`;
otherwise leave `p.unpair.1` unchanged. -/
private noncomputable def forceStep (B : ℕ → Prop) (p : ℕ) : ℕ :=
  open scoped Classical in
  if h : CanForce B p then Nat.find h else p.unpair.1

private theorem forceStep_turingReducible (B : ℕ → Prop) :
    (fun p => Part.some (forceStep B p)) ≤ᵀ turingJump (charPart B) := by
  refine RecursiveIn.iff_nat.2 ?_
  have hFindT : (fun p => Nat.rfind (p := fun w => (fun z => decide (z = 0)) <$>
      Part.some (if validForceExt (prefixMask B w.unpair.1) p w then 0 else 1))) ≤ᵀ charPart B :=
    RecursiveIn.iff_nat.2 (findForce_recursiveIn B)
  have hFind : Nat.RecursiveIn {turingJump (charPart B)} (fun p =>
      Nat.rfind (p := fun w => (fun z => decide (z = 0)) <$>
        Part.some (if validForceExt (prefixMask B w.unpair.1) p w then 0 else 1))) :=
    RecursiveIn.iff_nat.1 (hFindT.trans (turingReducible_turingJump (charPart B)))
  have hGuard := nat_recursiveIn_guard hFind
  have hCan : Nat.RecursiveIn {turingJump (charPart B)} (charPart (CanForce B)) :=
    RecursiveIn.iff_nat.1 (charPart_canForce_turingReducible B)
  have hid : Nat.RecursiveIn {turingJump (charPart B)} (fun p => Part.some p) :=
    nat_recursiveIn_of_primrec Primrec.id
  have hSearch : Nat.RecursiveIn {turingJump (charPart B)} (fun p =>
      (Nat.pair <$> charPart (CanForce B) p <*> Part.some p).bind fun q =>
        if q.unpair.1 = 0 then Part.some 0
        else Nat.rfind (p := fun w => (fun z => decide (z = 0)) <$>
          Part.some (if validForceExt (prefixMask B w.unpair.1) q.unpair.2 w then 0 else 1))) :=
    hGuard.comp (hCan.pair hid)
  have hSel : Primrec (fun r : ℕ =>
      if r.unpair.1 = 1 then r.unpair.2.unpair.1 else r.unpair.2.unpair.2.unpair.1) :=
    Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 1))
      (Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.snd.comp Primrec.unpair)
      (Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.snd.comp <|
        Primrec.unpair.comp <| Primrec.snd.comp Primrec.unpair)
  refine ((nat_recursiveIn_of_primrec hSel).comp (hCan.pair (hSearch.pair hid))).of_eq fun p => ?_
  by_cases hcf : CanForce B p
  · have h1 : charPart (CanForce B) p = Part.some 1 := Part.eq_some_iff.2 (one_mem_charPart hcf)
    let pred : ℕ →. Bool := fun w =>
      Part.some (decide ((if validForceExt (prefixMask B w.unpair.1) p w then 0 else 1) = 0))
    have hmem_find : Nat.find hcf ∈ Nat.rfind pred := by
      rw [Nat.mem_rfind]
      refine ⟨?_, fun {m} hm => ?_⟩
      · simp [pred, Nat.find_spec hcf]
      · have hnm : validForceExt (prefixMask B m.unpair.1) p m ≠ true := Nat.find_min hcf hm
        simp [pred, hnm]
    have hrf_eq : Nat.rfind pred = Part.some (Nat.find hcf) := Part.eq_some_iff.2 hmem_find
    ext y
    change y ∈ (Nat.pair <$> charPart (CanForce B) p <*>
      (Nat.pair <$> ((Nat.pair <$> charPart (CanForce B) p <*> Part.some p).bind _) <*>
        Part.some p)).bind _ ↔ y ∈ Part.some (forceStep B p)
    rw [h1]
    simp only [Seq.seq, Part.map_eq_map, Part.map_some, Part.bind_some, Nat.unpair_pair,
      Nat.one_ne_zero, ↓reduceIte]
    change y ∈ (Part.map (Nat.pair 1) ((Part.map Nat.pair (Nat.rfind pred)).bind fun f =>
      Part.some (f p))).bind _ ↔ y ∈ Part.some (forceStep B p)
    rw [hrf_eq]
    simp [forceStep, hcf]
  · have h0 : charPart (CanForce B) p = Part.some 0 := Part.eq_some_iff.2 (zero_mem_charPart hcf)
    ext y
    change y ∈ (Nat.pair <$> charPart (CanForce B) p <*>
      (Nat.pair <$> ((Nat.pair <$> charPart (CanForce B) p <*> Part.some p).bind _) <*>
        Part.some p)).bind _ ↔ y ∈ Part.some (forceStep B p)
    rw [h0]
    simp [Seq.seq, Part.map_eq_map, forceStep, hcf]

/-- Pad a finite string `s = (len, mask)` to odd length by setting bit `len` to `B (len / 2)`
whenever `len` is even. -/
private noncomputable def padOdd (B : ℕ → Prop) (s : ℕ) : ℕ :=
  open scoped Classical in
  let len := s.unpair.1
  let mask := s.unpair.2
  if len % 2 = 0 then
    Nat.pair (len + 1) (if B (len / 2) then setBit mask len else mask)
  else s

private theorem padOdd_turingReducible (B : ℕ → Prop) :
    (fun s => Part.some (padOdd B s)) ≤ᵀ charPart B := by
  refine RecursiveIn.iff_nat.2 ?_
  have hB : Nat.RecursiveIn {charPart B} (fun s => charPart B (s.unpair.1 / 2)) :=
    ((Nat.RecursiveIn.oracle _ (Set.mem_singleton _)).comp
      (nat_recursiveIn_of_primrec
        (Primrec.nat_div.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 2)))).of_eq
      fun s => part_some_bind_pfun _ _
  have hid : Nat.RecursiveIn {charPart B} (fun s => Part.some s) :=
    nat_recursiveIn_of_primrec Primrec.id
  have hcomb : Primrec (fun q : ℕ =>
      if q.unpair.1.unpair.1 % 2 = 0 then
        Nat.pair (q.unpair.1.unpair.1 + 1)
          (if q.unpair.2 = 1 then setBit q.unpair.1.unpair.2 q.unpair.1.unpair.1
           else q.unpair.1.unpair.2)
      else q.unpair.1) :=
    Primrec.ite
      (Primrec.eq.comp
        (Primrec.nat_mod.comp (Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.fst.comp Primrec.unpair)
          (Primrec.const 2))
        (Primrec.const 0))
      (Primrec₂.natPair.comp
        (Primrec.succ.comp <| Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.fst.comp Primrec.unpair)
        (Primrec.ite
          (Primrec.eq.comp (Primrec.snd.comp Primrec.unpair) (Primrec.const 1))
          (primrec₂_setBit.comp
            (Primrec.snd.comp <| Primrec.unpair.comp <| Primrec.fst.comp Primrec.unpair)
            (Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.fst.comp Primrec.unpair))
          (Primrec.snd.comp <| Primrec.unpair.comp <| Primrec.fst.comp Primrec.unpair)))
      (Primrec.fst.comp Primrec.unpair)
  refine ((nat_recursiveIn_of_primrec hcomb).comp (hid.pair hB)).of_eq fun s => ?_
  ext y
  change y ∈ (Nat.pair <$> Part.some s <*> charPart B (s.unpair.1 / 2)).bind _ ↔
    y ∈ Part.some (padOdd B s)
  unfold padOdd
  by_cases hBs : B (s.unpair.1 / 2)
  · have h1 : charPart B (s.unpair.1 / 2) = Part.some 1 := Part.eq_some_iff.2 (one_mem_charPart hBs)
    rw [h1]
    simp [Seq.seq, Part.map_eq_map, hBs]
  · have h0 : charPart B (s.unpair.1 / 2) = Part.some 0 := Part.eq_some_iff.2 (zero_mem_charPart hBs)
    rw [h0]
    simp [Seq.seq, Part.map_eq_map, hBs]

/-- Stage-`e` finite binary string `(len, mask)` in the relativized Friedberg jump inversion
construction for oracle `B` and target `C`. -/
private noncomputable def jumpInvStage (B C : ℕ → Prop) : ℕ → ℕ
  | 0 => Nat.pair 0 0
  | e + 1 =>
    open scoped Classical in
    let s₁ := padOdd B (forceStep B (Nat.pair (jumpInvStage B C e) e))
    let len₁ := s₁.unpair.1
    let mask₁ := s₁.unpair.2
    Nat.pair (len₁ + 1) (if C e then setBit mask₁ len₁ else mask₁)

/-- The set `A` constructed by finite-extension forcing for Friedberg jump inversion. -/
private def jumpInvSet (B C : ℕ → Prop) (x : ℕ) : Prop :=
  (jumpInvStage B C (x + 1)).unpair.2.testBit x = true

/-- Invariant satisfied by every stage `s = (len, mask)`: `mask < 2 ^ len` and all even bits `< len`
agree with `B`. -/
private def StageInv (B : ℕ → Prop) (s : ℕ) : Prop :=
  s.unpair.2 < 2 ^ s.unpair.1 ∧
  ∀ q < s.unpair.1, q % 2 = 0 → (s.unpair.2.testBit q = true ↔ B (q / 2))

private theorem forceStep_extends_and_inv (B : ℕ → Prop) {s e : ℕ} (hinv : StageInv B s) :
    s.unpair.1 ≤ (forceStep B (Nat.pair s e)).unpair.1 ∧
    (∀ q < s.unpair.1, (forceStep B (Nat.pair s e)).unpair.2.testBit q = s.unpair.2.testBit q) ∧
    StageInv B (forceStep B (Nat.pair s e)) := by
  unfold forceStep
  by_cases hcf : CanForce B (Nat.pair s e)
  · simp only [hcf, ↓reduceDIte]
    have hspec := (validForceExt_iff B (Nat.pair s e) (Nat.find hcf)).1 (Nat.find_spec hcf)
    simp only [Nat.unpair_pair] at hspec
    exact ⟨hspec.1, hspec.2.2.1, hspec.2.1, hspec.2.2.2.1⟩
  · simp only [hcf, ↓reduceDIte, Nat.unpair_pair]
    exact ⟨le_rfl, fun _ _ => trivial, hinv⟩

private theorem padOdd_extends_and_inv (B : ℕ → Prop) {s : ℕ} (hinv : StageInv B s) :
    s.unpair.1 ≤ (padOdd B s).unpair.1 ∧
    (∀ q < s.unpair.1, (padOdd B s).unpair.2.testBit q = s.unpair.2.testBit q) ∧
    (padOdd B s).unpair.1 % 2 = 1 ∧
    StageInv B (padOdd B s) := by
  unfold padOdd
  by_cases hmod : s.unpair.1 % 2 = 0
  · simp only [hmod, ↓reduceIte, Nat.unpair_pair, StageInv]
    refine ⟨Nat.le_succ _, fun q hq => ?_, by omega, ?_, fun q hq hqmod => ?_⟩
    · split_ifs
      · rw [testBit_setBit]
        have hne : s.unpair.1 ≠ q := ne_of_gt hq
        simp [hne]
      · rfl
    · split_ifs
      · exact setBit_lt_two_pow_succ hinv.1
      · exact lt_of_lt_of_le hinv.1 (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hlt | rfl
      · split_ifs
        · rw [testBit_setBit]
          have hne : s.unpair.1 ≠ q := ne_of_gt hlt
          simp [hne, hinv.2 q hlt hqmod]
        · exact hinv.2 q hlt hqmod
      · by_cases hB : B (s.unpair.1 / 2)
        · simp [hB, testBit_setBit]
        · have hfalse : s.unpair.2.testBit s.unpair.1 = false := Nat.testBit_lt_two_pow hinv.1
          simp [hB, hfalse]
  · simp only [hmod, ↓reduceIte]
    exact ⟨le_rfl, fun _ _ => trivial, by omega, hinv⟩

private theorem jumpInvStage_inv (B C : ℕ → Prop) : ∀ e, StageInv B (jumpInvStage B C e)
  | 0 => ⟨by simp [jumpInvStage], fun _ hq => absurd hq (by simp [jumpInvStage])⟩
  | e + 1 => by
    classical
    have ih := jumpInvStage_inv B C e
    have hF := forceStep_extends_and_inv B (e := e) ih
    have hP := padOdd_extends_and_inv B hF.2.2
    set s₁ := padOdd B (forceStep B (Nat.pair (jumpInvStage B C e) e))
    change StageInv B (Nat.pair (s₁.unpair.1 + 1)
      (if C e then setBit s₁.unpair.2 s₁.unpair.1 else s₁.unpair.2))
    refine ⟨?_, fun q hq hqmod => ?_⟩
    · simp only [Nat.unpair_pair]
      split_ifs
      · exact setBit_lt_two_pow_succ hP.2.2.2.1
      · exact lt_of_lt_of_le hP.2.2.2.1 (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    · simp only [Nat.unpair_pair] at hq ⊢
      have hne : s₁.unpair.1 ≠ q := by
        have hodd : s₁.unpair.1 % 2 = 1 := hP.2.2.1
        omega
      have hlt : q < s₁.unpair.1 := by omega
      split_ifs
      · rw [testBit_setBit]
        simp [hne, hP.2.2.2.2 q hlt hqmod]
      · exact hP.2.2.2.2 q hlt hqmod

private theorem jumpInvStage_succ_extends (B C : ℕ → Prop) (e : ℕ) :
    (jumpInvStage B C e).unpair.1 + 1 ≤ (jumpInvStage B C (e + 1)).unpair.1 ∧
    ∀ q < (jumpInvStage B C e).unpair.1,
      (jumpInvStage B C (e + 1)).unpair.2.testBit q = (jumpInvStage B C e).unpair.2.testBit q := by
  classical
  have hinv := jumpInvStage_inv B C e
  have hF := forceStep_extends_and_inv B (e := e) hinv
  have hP := padOdd_extends_and_inv B hF.2.2
  set s₁ := padOdd B (forceStep B (Nat.pair (jumpInvStage B C e) e))
  have hle : (jumpInvStage B C e).unpair.1 ≤ s₁.unpair.1 := le_trans hF.1 hP.1
  change (jumpInvStage B C e).unpair.1 + 1 ≤
      (Nat.pair (s₁.unpair.1 + 1) (if C e then setBit s₁.unpair.2 s₁.unpair.1 else s₁.unpair.2)).unpair.1 ∧
    ∀ q < (jumpInvStage B C e).unpair.1,
      (Nat.pair (s₁.unpair.1 + 1) (if C e then setBit s₁.unpair.2 s₁.unpair.1 else s₁.unpair.2)).unpair.2.testBit q =
        (jumpInvStage B C e).unpair.2.testBit q
  simp only [Nat.unpair_pair]
  refine ⟨by omega, fun q hq => ?_⟩
  have hqs1 : q < s₁.unpair.1 := lt_of_lt_of_le hq hle
  have hne : s₁.unpair.1 ≠ q := ne_of_gt hqs1
  have hmid : s₁.unpair.2.testBit q = (jumpInvStage B C e).unpair.2.testBit q := by
    rw [hP.2.1 q (lt_of_lt_of_le hq hF.1), hF.2.1 q hq]
  split_ifs
  · rw [testBit_setBit]; simp [hne, hmid]
  · exact hmid

private theorem jumpInvStage_len_ge (B C : ℕ → Prop) : ∀ e, e ≤ (jumpInvStage B C e).unpair.1
  | 0 => Nat.zero_le _
  | e + 1 => le_trans (Nat.succ_le_succ (jumpInvStage_len_ge B C e))
      (jumpInvStage_succ_extends B C e).1

private theorem jumpInvStage_extends_of_le (B C : ℕ → Prop) {e₁ e₂ : ℕ} (hle : e₁ ≤ e₂) :
    (jumpInvStage B C e₁).unpair.1 ≤ (jumpInvStage B C e₂).unpair.1 ∧
    ∀ q < (jumpInvStage B C e₁).unpair.1,
      (jumpInvStage B C e₂).unpair.2.testBit q = (jumpInvStage B C e₁).unpair.2.testBit q := by
  induction hle with
  | refl => exact ⟨le_rfl, fun _ _ => rfl⟩
  | @step m _ ih =>
    have hstep := jumpInvStage_succ_extends B C m
    refine ⟨le_trans ih.1 (Nat.le_of_succ_le hstep.1), fun q hq => ?_⟩
    rw [hstep.2 q (lt_of_lt_of_le hq ih.1), ih.2 q hq]

private theorem jumpInvStage_testBit_iff_jumpInvSet (B C : ℕ → Prop) {e q : ℕ}
    (hq : q < (jumpInvStage B C e).unpair.1) :
    (jumpInvStage B C e).unpair.2.testBit q = true ↔ jumpInvSet B C q := by
  unfold jumpInvSet
  rcases le_total e (q + 1) with hle | hle
  · rw [(jumpInvStage_extends_of_le B C hle).2 q hq]
  · have hq' : q < (jumpInvStage B C (q + 1)).unpair.1 :=
      lt_of_lt_of_le (Nat.lt_succ_self q) (jumpInvStage_len_ge B C (q + 1))
    rw [(jumpInvStage_extends_of_le B C hle).2 q hq']

private theorem jumpInvSet_even_iff (B C : ℕ → Prop) (k : ℕ) :
    jumpInvSet B C (2 * k) ↔ B k := by
  have hlt : 2 * k < (jumpInvStage B C (2 * k + 1)).unpair.1 :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (jumpInvStage_len_ge B C (2 * k + 1))
  rw [← jumpInvStage_testBit_iff_jumpInvSet B C hlt]
  simpa using (jumpInvStage_inv B C (2 * k + 1)).2 (2 * k) hlt (by omega)

private theorem jumpInvSet_codeBit_iff (B C : ℕ → Prop) (e : ℕ) :
    jumpInvSet B C (padOdd B (forceStep B (Nat.pair (jumpInvStage B C e) e))).unpair.1 ↔ C e := by
  classical
  set s₁ := padOdd B (forceStep B (Nat.pair (jumpInvStage B C e) e))
  have hinv := jumpInvStage_inv B C e
  have hF := forceStep_extends_and_inv B (e := e) hinv
  have hP := padOdd_extends_and_inv B hF.2.2
  have hlt : s₁.unpair.1 < (jumpInvStage B C (e + 1)).unpair.1 := by
    change s₁.unpair.1 <
      (Nat.pair (s₁.unpair.1 + 1) (if C e then setBit s₁.unpair.2 s₁.unpair.1 else s₁.unpair.2)).unpair.1
    simp
  rw [← jumpInvStage_testBit_iff_jumpInvSet B C hlt]
  change (Nat.pair (s₁.unpair.1 + 1)
    (if C e then setBit s₁.unpair.2 s₁.unpair.1 else s₁.unpair.2)).unpair.2.testBit s₁.unpair.1 = true ↔ C e
  simp only [Nat.unpair_pair]
  by_cases hCe : C e
  · simp [hCe, testBit_setBit]
  · have hfalse : s₁.unpair.2.testBit s₁.unpair.1 = false := Nat.testBit_lt_two_pow hP.2.2.2.1
    simp [hCe, hfalse]

/-- Key forcing equivalence: `e ∈ A'` if and only if `CanForce B (σ_e, e)` holds at stage `e`. -/
private theorem jumpSet_jumpInvSet_iff_canForce (B C : ℕ → Prop) (e : ℕ) :
    jumpSet (charPart (jumpInvSet B C)) e ↔ CanForce B (Nat.pair (jumpInvStage B C e) e) := by
  constructor
  · intro hdom
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.1 hdom
    obtain ⟨k, mask, hagree, hmem⟩ := evalOracle_charPart_iff_exists_evalnBitmask.1 hy
    let len' := max (jumpInvStage B C e).unpair.1 k
    let mask' := prefixMask (jumpInvSet B C) len'
    refine ⟨Nat.pair len' mask', (validForceExt_iff B (Nat.pair (jumpInvStage B C e) e)
      (Nat.pair len' mask')).2 ?_⟩
    simp only [Nat.unpair_pair]
    refine ⟨le_max_left _ _, prefixMask_lt_two_pow _ _, fun q hq => ?_, fun q hq hmod => ?_, ?_⟩
    · rw [Bool.eq_iff_iff, testBit_prefixMask _ (lt_of_lt_of_le hq (le_max_left _ _)),
        jumpInvStage_testBit_iff_jumpInvSet B C hq]
    · rw [testBit_prefixMask _ hq]
      have h2 : q = 2 * (q / 2) := by omega
      conv_lhs => rw [h2]
      exact jumpInvSet_even_iff B C (q / 2)
    · have hmem' : y ∈ evalnBitmask len' mask' (ofNat OracleCode e) e :=
        evalnBitmask_mono (le_max_right _ _) (fun q hq => by
          rw [Bool.eq_iff_iff, hagree q hq,
            testBit_prefixMask _ (lt_of_lt_of_le hq (le_max_right _ _))]) hmem
      exact Option.isSome_iff_exists.2 ⟨y, hmem'⟩
  · intro hcf
    have hspec := (validForceExt_iff B (Nat.pair (jumpInvStage B C e) e) (Nat.find hcf)).1
      (Nat.find_spec hcf)
    simp only [Nat.unpair_pair] at hspec
    set w := Nat.find hcf
    have hfw : forceStep B (Nat.pair (jumpInvStage B C e) e) = w := by
      simp [forceStep, hcf, w]
    have hinv := jumpInvStage_inv B C e
    have hF := forceStep_extends_and_inv B (e := e) hinv
    have hP := padOdd_extends_and_inv B hF.2.2
    set s₁ := padOdd B (forceStep B (Nat.pair (jumpInvStage B C e) e))
    have hw_le_s1 : w.unpair.1 ≤ s₁.unpair.1 := by simpa [hfw] using hP.1
    have hagree_A : ∀ q < w.unpair.1, w.unpair.2.testBit q = true ↔ jumpInvSet B C q := by
      intro q hq
      have hqs1 : q < s₁.unpair.1 := lt_of_lt_of_le hq hw_le_s1
      have hqsucc : q < (jumpInvStage B C (e + 1)).unpair.1 := by
        change q < (Nat.pair (s₁.unpair.1 + 1) _).unpair.1
        simp; omega
      rw [← jumpInvStage_testBit_iff_jumpInvSet B C hqsucc]
      have hbit_succ : (jumpInvStage B C (e + 1)).unpair.2.testBit q = s₁.unpair.2.testBit q := by
        classical
        change (Nat.pair (s₁.unpair.1 + 1)
          (if C e then setBit s₁.unpair.2 s₁.unpair.1 else s₁.unpair.2)).unpair.2.testBit q = _
        simp only [Nat.unpair_pair]
        have hne : s₁.unpair.1 ≠ q := ne_of_gt hqs1
        split_ifs
        · rw [testBit_setBit]; simp [hne]
        · rfl
      rw [hbit_succ]
      have hs1_eq : s₁.unpair.2.testBit q = w.unpair.2.testBit q := by
        have := hP.2.1 q (by simpa [hfw] using hq)
        simpa [hfw] using this
      rw [hs1_eq]
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hspec.2.2.2.2
    exact Part.dom_iff_mem.2 ⟨y, evalnBitmask_sound_charPart hagree_A hy⟩

/-- Unified primitive-recursion oracle computability of `jumpInvStage B C` relative to any oracle `G`
that computes `B'` and can supply bit `C e` given `(e, len₁)`. -/
private theorem jumpInvStage_turingReducible_of_oracle {B C : ℕ → Prop} {G : ℕ →. ℕ}
    (hJ : turingJump (charPart B) ≤ᵀ G)
    {bitOracle : ℕ →. ℕ} (hbit : bitOracle ≤ᵀ G)
    (hbit_eq : ∀ e, bitOracle (Nat.pair e
        (padOdd B (forceStep B (Nat.pair (jumpInvStage B C e) e))).unpair.1) = charPart C e) :
    (fun e => Part.some (jumpInvStage B C e)) ≤ᵀ G := by
  refine RecursiveIn.iff_nat.2 ?_
  have hForce : Nat.RecursiveIn {G} (fun p => Part.some (forceStep B p)) :=
    RecursiveIn.iff_nat.1 ((forceStep_turingReducible B).trans hJ)
  have hPad : Nat.RecursiveIn {G} (fun s => Part.some (padOdd B s)) :=
    RecursiveIn.iff_nat.1
      (((padOdd_turingReducible B).trans (turingReducible_turingJump (charPart B))).trans hJ)
  have hBitG : Nat.RecursiveIn {G} bitOracle := RecursiveIn.iff_nat.1 hbit
  -- Map `r = Nat.pair a (Nat.pair e s)` to `s₁ = padOdd B (forceStep B (Nat.pair s e))`
  have hswap : Primrec (fun r : ℕ => Nat.pair r.unpair.2.unpair.2 r.unpair.2.unpair.1) :=
    Primrec₂.natPair.comp
      (Primrec.snd.comp <| Primrec.unpair.comp <| Primrec.snd.comp Primrec.unpair)
      (Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.snd.comp Primrec.unpair)
  have hs1 : Nat.RecursiveIn {G} (fun r =>
      Part.some (padOdd B (forceStep B (Nat.pair r.unpair.2.unpair.2 r.unpair.2.unpair.1)))) := by
    have hf1 : Nat.RecursiveIn {G} (fun r =>
        Part.some (forceStep B (Nat.pair r.unpair.2.unpair.2 r.unpair.2.unpair.1))) :=
      (hForce.comp (nat_recursiveIn_of_primrec hswap)).of_eq fun r => part_some_bind_eq _ _
    exact (hPad.comp hf1).of_eq fun r => part_some_bind_eq _ _
  have heProj : Nat.RecursiveIn {G} (fun r => Part.some r.unpair.2.unpair.1) :=
    nat_recursiveIn_of_primrec
      (Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.snd.comp Primrec.unpair)
  have hlen1 : Nat.RecursiveIn {G} (fun r =>
      Part.some (padOdd B (forceStep B (Nat.pair r.unpair.2.unpair.2 r.unpair.2.unpair.1))).unpair.1) :=
    ((nat_recursiveIn_of_primrec (Primrec.fst.comp Primrec.unpair)).comp hs1).of_eq fun r =>
      part_some_bind_eq _ _
  have hBitAt : Nat.RecursiveIn {G} (fun r =>
      bitOracle (Nat.pair r.unpair.2.unpair.1
        (padOdd B (forceStep B (Nat.pair r.unpair.2.unpair.2 r.unpair.2.unpair.1))).unpair.1)) := by
    refine (hBitG.comp (heProj.pair hlen1)).of_eq fun r => ?_
    ext y
    change y ∈ (Nat.pair <$> Part.some _ <*> Part.some _).bind (fun z => bitOracle z) ↔ _
    simp [Seq.seq, Part.map_eq_map]
  have hupd : Primrec (fun q : ℕ =>
      Nat.pair (q.unpair.1.unpair.1 + 1)
        (if q.unpair.2 = 1 then setBit q.unpair.1.unpair.2 q.unpair.1.unpair.1
         else q.unpair.1.unpair.2)) :=
    Primrec₂.natPair.comp
      (Primrec.succ.comp <| Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.fst.comp Primrec.unpair)
      (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.unpair) (Primrec.const 1))
        (primrec₂_setBit.comp
          (Primrec.snd.comp <| Primrec.unpair.comp <| Primrec.fst.comp Primrec.unpair)
          (Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.fst.comp Primrec.unpair))
        (Primrec.snd.comp <| Primrec.unpair.comp <| Primrec.fst.comp Primrec.unpair))
  have hstep : Nat.RecursiveIn {G} (fun r =>
      (bitOracle (Nat.pair r.unpair.2.unpair.1
        (padOdd B (forceStep B (Nat.pair r.unpair.2.unpair.2 r.unpair.2.unpair.1))).unpair.1)).map
      fun b =>
        let s₁ := padOdd B (forceStep B (Nat.pair r.unpair.2.unpair.2 r.unpair.2.unpair.1))
        Nat.pair (s₁.unpair.1 + 1) (if b = 1 then setBit s₁.unpair.2 s₁.unpair.1 else s₁.unpair.2)) := by
    refine ((nat_recursiveIn_of_primrec hupd).comp (hs1.pair hBitAt)).of_eq fun r => ?_
    ext y
    change y ∈ (Nat.pair <$> Part.some _ <*> bitOracle _).bind _ ↔ _
    simp [Seq.seq, Part.map_eq_map, Part.mem_bind_iff, Part.mem_map_iff, eq_comm]
  have harg : Primrec (fun e : ℕ => Nat.pair 0 e) :=
    Primrec₂.natPair.comp (Primrec.const 0) Primrec.id
  refine ((Nat.RecursiveIn.prec Nat.RecursiveIn.zero hstep).comp
    (nat_recursiveIn_of_primrec harg)).of_eq fun e => ?_
  rw [part_some_bind_eq]
  dsimp only [Nat.unpaired]
  rw [Nat.unpair_pair]
  induction e with
  | zero => rfl
  | succ e ih =>
    dsimp only
    rw [ih, part_some_bind_eq]
    simp only [Nat.unpair_pair]
    rw [hbit_eq e]
    conv_rhs => unfold jumpInvStage
    by_cases hCe : C e
    · have h1 : charPart C e = Part.some 1 := Part.eq_some_iff.2 (one_mem_charPart hCe)
      simp [h1, hCe]
    · have h0 : charPart C e = Part.some 0 := Part.eq_some_iff.2 (zero_mem_charPart hCe)
      simp [h0, hCe]

/-- **Relativized Friedberg Jump Inversion Theorem** (Friedberg 1957; Soare Ch. VI, Theorem 6.3.1):
for any predicates `B, C : ℕ → Prop` with `B' ≤_T C`, there exists a predicate `A : ℕ → Prop` such
that `B ≤_T A` and `A' ≡_T A ⊕ B' ≡_T C`. -/
theorem relativized_friedberg_jump_inversion {B C : ℕ → Prop}
    (hBC : turingJump (charPart B) ≤ᵀ charPart C) :
    ∃ A : ℕ → Prop,
      charPart B ≤ᵀ charPart A ∧
      turingJump (charPart A) ≡ᵀ charPart C ∧
      turingJump (charPart A) ≡ᵀ turingJoin (charPart A) (turingJump (charPart B)) := by
  let A : ℕ → Prop := jumpInvSet B C
  -- 1. `B ≤_T A` (coded on even bits)
  have hBA : charPart B ≤ᵀ charPart A :=
    manyOneReducible_imp_charPart_turingReducible
      ⟨fun k => 2 * k, Primrec.nat_double.to_comp, fun k => (jumpInvSet_even_iff B C k).symm⟩
  -- 2. `jumpInvStage B C ≤_T C`
  have hStageC : (fun e => Part.some (jumpInvStage B C e)) ≤ᵀ charPart C := by
    refine jumpInvStage_turingReducible_of_oracle hBC
      (bitOracle := fun q => charPart C q.unpair.1) ?_ (fun e => by simp)
    refine RecursiveIn.iff_nat.2 ?_
    exact ((Nat.RecursiveIn.oracle _ (Set.mem_singleton _)).comp
      (nat_recursiveIn_of_primrec (Primrec.fst.comp Primrec.unpair))).of_eq fun q =>
        part_some_bind_pfun _ _
  -- 3. `A' ≤_T C`
  have hJumpAC : turingJump (charPart A) ≤ᵀ charPart C := by
    have hCanC : charPart (CanForce B) ≤ᵀ charPart C :=
      (charPart_canForce_turingReducible B).trans hBC
    refine RecursiveIn.iff_nat.2 ?_
    have hSt : Nat.RecursiveIn {charPart C} (fun e => Part.some (jumpInvStage B C e)) :=
      RecursiveIn.iff_nat.1 hStageC
    have hid : Nat.RecursiveIn {charPart C} (fun e => Part.some e) :=
      nat_recursiveIn_of_primrec Primrec.id
    have hCC : Nat.RecursiveIn {charPart C} (charPart (CanForce B)) :=
      RecursiveIn.iff_nat.1 hCanC
    refine (hCC.comp (hSt.pair hid)).of_eq fun e => ?_
    ext y
    change y ∈ (Nat.pair <$> Part.some (jumpInvStage B C e) <*> Part.some e).bind
        (fun z => charPart (CanForce B) z) ↔ y ∈ charPart (jumpSet (charPart A)) e
    simp only [Seq.seq, Part.map_eq_map, Part.map_some, Part.bind_some, mem_charPart_iff]
    change (CanForce B (Nat.pair (jumpInvStage B C e) e) ∧ y = 1 ∨
        ¬ CanForce B (Nat.pair (jumpInvStage B C e) e) ∧ y = 0) ↔
      (jumpSet (charPart (jumpInvSet B C)) e ∧ y = 1 ∨
        ¬ jumpSet (charPart (jumpInvSet B C)) e ∧ y = 0)
    rw [jumpSet_jumpInvSet_iff_canForce B C e]
  -- 4. `jumpInvStage B C ≤_T A ⊕ B'`
  let J := turingJoin (charPart A) (turingJump (charPart B))
  have hStageJ : (fun e => Part.some (jumpInvStage B C e)) ≤ᵀ J := by
    refine jumpInvStage_turingReducible_of_oracle
      (turingReducible_turingJoin_right (charPart A) (turingJump (charPart B)))
      (bitOracle := fun q => charPart A q.unpair.2) ?_ (fun e => ?_)
    · have hAJ : charPart A ≤ᵀ J :=
        turingReducible_turingJoin_left (charPart A) (turingJump (charPart B))
      refine RecursiveIn.iff_nat.2 ?_
      exact ((RecursiveIn.iff_nat.1 hAJ).comp
        (nat_recursiveIn_of_primrec (Primrec.snd.comp Primrec.unpair))).of_eq fun q =>
          part_some_bind_pfun _ _
    · simp only [Nat.unpair_pair]
      unfold charPart
      by_cases hCe : C e
      · have hAe : A (padOdd B (forceStep B (Nat.pair (jumpInvStage B C e) e))).unpair.1 :=
          (jumpInvSet_codeBit_iff B C e).2 hCe
        simp [hCe, hAe]
      · have hnA : ¬ A (padOdd B (forceStep B (Nat.pair (jumpInvStage B C e) e))).unpair.1 :=
          fun h => hCe ((jumpInvSet_codeBit_iff B C e).1 h)
        simp [hCe, hnA]
  -- 5. `C ≤_T A ⊕ B'`
  have hCJ : charPart C ≤ᵀ J := by
    refine RecursiveIn.iff_nat.2 ?_
    have hSt : Nat.RecursiveIn {J} (fun e => Part.some (jumpInvStage B C e)) :=
      RecursiveIn.iff_nat.1 hStageJ
    have hid : Nat.RecursiveIn {J} (fun e => Part.some e) :=
      nat_recursiveIn_of_primrec Primrec.id
    have hBJ : turingJump (charPart B) ≤ᵀ J :=
      turingReducible_turingJoin_right (charPart A) (turingJump (charPart B))
    have hForce : Nat.RecursiveIn {J} (fun p => Part.some (forceStep B p)) :=
      RecursiveIn.iff_nat.1 ((forceStep_turingReducible B).trans hBJ)
    have hPad : Nat.RecursiveIn {J} (fun s => Part.some (padOdd B s)) :=
      RecursiveIn.iff_nat.1
        (((padOdd_turingReducible B).trans (turingReducible_turingJump (charPart B))).trans hBJ)
    have hA : Nat.RecursiveIn {J} (charPart A) :=
      RecursiveIn.iff_nat.1 (turingReducible_turingJoin_left (charPart A) (turingJump (charPart B)))
    have hF1 : Nat.RecursiveIn {J} (fun e =>
        Part.some (forceStep B (Nat.pair (jumpInvStage B C e) e))) := by
      refine (hForce.comp (hSt.pair hid)).of_eq fun e => ?_
      ext y
      change y ∈ (Nat.pair <$> Part.some _ <*> Part.some _).bind _ ↔ _
      simp [Seq.seq, Part.map_eq_map]
    have hP1 : Nat.RecursiveIn {J} (fun e =>
        Part.some (padOdd B (forceStep B (Nat.pair (jumpInvStage B C e) e)))) :=
      (hPad.comp hF1).of_eq fun e => part_some_bind_eq _ _
    have hLen : Nat.RecursiveIn {J} (fun e =>
        Part.some (padOdd B (forceStep B (Nat.pair (jumpInvStage B C e) e))).unpair.1) :=
      ((nat_recursiveIn_of_primrec (Primrec.fst.comp Primrec.unpair)).comp hP1).of_eq fun e =>
        part_some_bind_eq _ _
    refine (hA.comp hLen).of_eq fun e => ?_
    rw [part_some_bind_pfun]
    unfold charPart
    by_cases hCe : C e
    · have hAe : A (padOdd B (forceStep B (Nat.pair (jumpInvStage B C e) e))).unpair.1 :=
        (jumpInvSet_codeBit_iff B C e).2 hCe
      simp [hCe, hAe]
    · have hnA : ¬ A (padOdd B (forceStep B (Nat.pair (jumpInvStage B C e) e))).unpair.1 :=
        fun h => hCe ((jumpInvSet_codeBit_iff B C e).1 h)
      simp [hCe, hnA]
  -- 6. `A ⊕ B' ≤_T A'`
  have hJJumpA : J ≤ᵀ turingJump (charPart A) :=
    turingJoin_turingReducible (turingReducible_turingJump (charPart A)) (turingJump_mono hBA)
  exact ⟨A, hBA, ⟨hJumpAC, hCJ.trans hJJumpA⟩, ⟨hJumpAC.trans hCJ, hJJumpA⟩⟩

/-- **Friedberg Jump Inversion Theorem** (Friedberg 1957; Soare Ch. VI, Theorem 6.3.1):
for every predicate `C : ℕ → Prop` with `∅' ≤_T C`, there exists a predicate `A : ℕ → Prop` such
that `A' ≡_T C` and `A' ≡_T A ⊕ ∅'`. -/
theorem friedberg_jump_inversion {C : ℕ → Prop}
    (hC : charPart (emptyJumpSet 1) ≤ᵀ charPart C) :
    ∃ A : ℕ → Prop,
      turingJump (charPart A) ≡ᵀ charPart C ∧
      turingJump (charPart A) ≡ᵀ turingJoin (charPart A) (charPart (emptyJumpSet 1)) := by
  obtain ⟨A, _, hAC, hGL1⟩ := relativized_friedberg_jump_inversion (B := fun _ => False) hC
  exact ⟨A, hAC, hGL1⟩

/-- **Friedberg Jump Inversion Theorem (Turing Degree form)**: every set Turing degree `≥ 0'`
lies in the image of the Turing jump operator `turingDegreeJump`. -/
theorem friedberg_jump_inversion_turingDegree {C : ℕ → Prop}
    (hC : turingDegreeJump zeroDegree ≤ turingDegree (charPart C)) :
    ∃ A : ℕ → Prop, turingDegreeJump (turingDegree (charPart A)) = turingDegree (charPart C) := by
  have hC' : charPart (emptyJumpSet 1) ≤ᵀ charPart C := by
    rw [← turingDegree_le_iff]
    simpa [turingDegree_charPart_emptyJumpSet 1] using hC
  obtain ⟨A, hAC, _⟩ := friedberg_jump_inversion hC'
  exact ⟨A, turingDegree_eq_iff.2 hAC⟩

/-- **Iterated Friedberg Jump Inversion**: for every `n : ℕ` and every predicate `C : ℕ → Prop`
with `∅^{(n)} ≤_T C`, there exists `A : ℕ → Prop` with `A^{(n)} ≡_T C`. -/
theorem iterated_jump_inversion :
    ∀ (n : ℕ) {C : ℕ → Prop},
      charPart (emptyJumpSet n) ≤ᵀ charPart C →
      ∃ A : ℕ → Prop, iteratedJump n (charPart A) ≡ᵀ charPart C
  | 0, C, _ => ⟨C, TuringEquivalent.refl (charPart C)⟩
  | n + 1, C, hC => by
    obtain ⟨D, hBD, hDC, _⟩ := relativized_friedberg_jump_inversion (B := emptyJumpSet n) hC
    obtain ⟨A, hAD⟩ := iterated_jump_inversion n hBD
    refine ⟨A, ?_⟩
    have hJumpAD : iteratedJump (n + 1) (charPart A) ≡ᵀ turingJump (charPart D) :=
      ⟨turingJump_mono hAD.1, turingJump_mono hAD.2⟩
    exact TuringEquivalent.trans _ _ _ hJumpAD hDC

/-- **Iterated Friedberg Jump Inversion (Turing Degree form)**: every set Turing degree `≥ 0^{(n)}`
lies in the image of the `n`-th iterated Turing jump `turingDegreeJump^[n]`. -/
theorem iterated_jump_inversion_turingDegree (n : ℕ) {C : ℕ → Prop}
    (hC : (turingDegreeJump^[n]) zeroDegree ≤ turingDegree (charPart C)) :
    ∃ A : ℕ → Prop, (turingDegreeJump^[n]) (turingDegree (charPart A)) = turingDegree (charPart C) := by
  have hC' : charPart (emptyJumpSet n) ≤ᵀ charPart C := by
    rw [← turingDegree_le_iff, turingDegree_charPart_emptyJumpSet n]
    exact hC
  obtain ⟨A, hAC⟩ := iterated_jump_inversion n hC'
  refine ⟨A, ?_⟩
  have hiter : ∀ k (f : ℕ →. ℕ), (turingDegreeJump^[k]) (turingDegree f) = turingDegree (iteratedJump k f) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro f
      rw [Function.iterate_succ_apply', ih f, iteratedJump, turingDegreeJump_mk]
  rw [hiter n (charPart A)]
  exact turingDegree_eq_iff.2 hAC

end TruthMines.Core.Computability.ArithmeticalHierarchy
