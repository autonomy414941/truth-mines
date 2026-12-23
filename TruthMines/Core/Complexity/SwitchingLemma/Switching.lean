module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import TruthMines.Core.Complexity.SwitchingLemma.Formula

/-!
# Håstad's switching lemma via Razborov's canonical decision tree encoding

Given a width-`k` DNF `F` and a restriction `ρ`, `canonicalDT F ρ` constructs the canonical
decision tree that repeatedly finds the first term not falsified by the current restriction and
queries all of its remaining free variables.

The counting switching lemma (`hastad_switching_counting`) proves that among restrictions extending
a base restriction `ρ₀` and leaving `ℓ` variables free, the number under which `canonicalDT F ρ`
has depth at least `t` is at most `(4 * k) ^ t` times the number of extensions of `ρ₀` leaving
`ℓ - t` variables free.  The proof uses an inductive encoding relation `BadEncode` (following
Razborov 1995 and Beame 1994) and bounds every fiber directly without an explicit code alphabet.

Main results:
* `hastad_switching_counting` / `hastad_switching_counting_cnf`: counting form over
  `restrictsSet ρ₀ ℓ` for `k`-DNFs and `k`-CNFs;
* `hastad_switching_lemma` / `hastad_switching_lemma_cnf`: probability form
  `≤ (10 * k * s / n) ^ t` over `restrictSet n s`;
* `hastad_switching_lemma_relative`: probability form over `restrictsSet ρ₀ ℓ`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Complexity.SwitchingLemma

variable {n : ℕ}

/-! ### Canonical decision tree -/

/-- Query every variable in `vs` in sequence, short-circuiting to `leaf true` once `T` is
satisfied and otherwise continuing with `cont` on the refined restriction. -/
def queryBlock (T : Restriction n) : List (Fin n) → Restriction n → (Restriction n → DT n) → DT n
  | [], ρ, cont => if restricts T ρ then .leaf true else cont ρ
  | i :: is, ρ, cont =>
      .query i
        (queryBlock T is (assign ρ i true) cont)
        (queryBlock T is (assign ρ i false) cont)

private lemma queryBlock_eval (T : Restriction n) (vs : List (Fin n)) (ρ : Restriction n)
    (cont : Restriction n → DT n) (x : Fin n → Bool)
    (hnd : vs.Nodup) (hfree : ∀ i ∈ vs, ρ i = none) :
    (queryBlock T vs ρ cont).eval x =
      if restricts T (setAll ρ vs.toFinset x) then true
      else (cont (setAll ρ vs.toFinset x)).eval x := by
  induction vs generalizing ρ with
  | nil =>
    have hset : setAll ρ (∅ : Finset (Fin n)) x = ρ := by funext j; simp [setAll]
    by_cases h : restricts T ρ <;> simp [queryBlock, hset, h, DT.eval]
  | cons i is ih =>
    rcases List.nodup_cons.mp hnd with ⟨hi_not, his_nd⟩
    have hi_free : ρ i = none := hfree i (List.mem_cons_self ..)
    have hstep : ∀ b : Bool,
        setAll (assign ρ i b) is.toFinset x =
          setAll ρ (insert i is.toFinset) (Function.update x i b) := by
      intro b
      funext j
      by_cases hji : j = i
      · subst hji; simp [setAll, assign, hi_not]
      · by_cases hj : j ∈ is.toFinset <;> simp [setAll, assign, hji, hj]
    have hfree_is : ∀ b : Bool, ∀ j ∈ is, assign ρ i b j = none := by
      intro b j hj
      have hji : j ≠ i := fun heq => hi_not (heq ▸ hj)
      simp [assign, Function.update_of_ne hji, hfree j (List.mem_cons_of_mem i hj)]
    simp only [queryBlock, DT.eval]
    cases hx : x i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih (assign ρ i false) his_nd (hfree_is false)]
      have hupd : Function.update x i false = x := by
        funext j; by_cases h : j = i
        · subst h; simp [hx]
        · simp [h]
      simp only [List.toFinset_cons, hstep false, hupd]
    · simp only [↓reduceIte]
      rw [ih (assign ρ i true) his_nd (hfree_is true)]
      have hupd : Function.update x i true = x := by
        funext j; by_cases h : j = i
        · subst h; simp [hx]
        · simp [h]
      simp only [List.toFinset_cons, hstep true, hupd]

private lemma queryBlock_depth_ge_iff (T : Restriction n) (vs : List (Fin n)) (ρ : Restriction n)
    (cont : Restriction n → DT n) (t : ℕ) (hnd : vs.Nodup) :
    t ≤ (queryBlock T vs ρ cont).depth ↔
      t ≤ vs.length ∨
        ∃ α : Fin n → Bool,
          ¬ restricts T (setAll ρ vs.toFinset α) ∧
          t - vs.length ≤ (cont (setAll ρ vs.toFinset α)).depth := by
  induction vs generalizing ρ t with
  | nil =>
    cases t with
    | zero => simp [queryBlock]
    | succ t =>
      have hset : ∀ α : Fin n → Bool, setAll ρ (∅ : Finset (Fin n)) α = ρ :=
        fun _ => by funext j; simp [setAll]
      simp only [queryBlock, List.length_nil, List.toFinset_nil, Nat.sub_zero, hset]
      by_cases h : restricts T ρ
      · simp [h, DT.depth]
      · simp only [h, ↓reduceIte, not_false_eq_true, true_and]
        constructor
        · intro hd; exact Or.inr ⟨fun _ => false, hd⟩
        · rintro (habs | ⟨_, hd⟩)
          · omega
          · exact hd
  | cons i is ih =>
    rcases List.nodup_cons.mp hnd with ⟨hi_not, his_nd⟩
    cases t with
    | zero => simp [queryBlock]
    | succ t =>
      simp only [queryBlock, DT.depth, Nat.succ_le_succ_iff, le_max_iff, List.length_cons,
        Nat.succ_sub_succ_eq_sub, List.toFinset_cons]
      rw [ih (assign ρ i true) t his_nd, ih (assign ρ i false) t his_nd]
      constructor
      · rintro (⟨h | ⟨α, hnr, hd⟩⟩ | ⟨h | ⟨α, hnr, hd⟩⟩)
        · exact Or.inl h
        · refine Or.inr ⟨Function.update α i true, ?_, ?_⟩
          · have heq : setAll ρ (insert i is.toFinset) (Function.update α i true) =
                setAll (assign ρ i true) is.toFinset α := by
              funext j
              by_cases hji : j = i
              · subst hji; simp [setAll, assign, hi_not]
              · by_cases hj : j ∈ is.toFinset <;> simp [setAll, assign, hji, hj]
            rwa [heq]
          · have heq : setAll ρ (insert i is.toFinset) (Function.update α i true) =
                setAll (assign ρ i true) is.toFinset α := by
              funext j
              by_cases hji : j = i
              · subst hji; simp [setAll, assign, hi_not]
              · by_cases hj : j ∈ is.toFinset <;> simp [setAll, assign, hji, hj]
            rwa [heq]
        · exact Or.inl h
        · refine Or.inr ⟨Function.update α i false, ?_, ?_⟩
          · have heq : setAll ρ (insert i is.toFinset) (Function.update α i false) =
                setAll (assign ρ i false) is.toFinset α := by
              funext j
              by_cases hji : j = i
              · subst hji; simp [setAll, assign, hi_not]
              · by_cases hj : j ∈ is.toFinset <;> simp [setAll, assign, hji, hj]
            rwa [heq]
          · have heq : setAll ρ (insert i is.toFinset) (Function.update α i false) =
                setAll (assign ρ i false) is.toFinset α := by
              funext j
              by_cases hji : j = i
              · subst hji; simp [setAll, assign, hi_not]
              · by_cases hj : j ∈ is.toFinset <;> simp [setAll, assign, hji, hj]
            rwa [heq]
      · rintro (h | ⟨α, hnr, hd⟩)
        · exact Or.inl (Or.inl h)
        · cases hb : α i
          · refine Or.inr (Or.inr ⟨α, ?_, ?_⟩)
            · have heq : setAll (assign ρ i false) is.toFinset α =
                  setAll ρ (insert i is.toFinset) α := by
                have := setAll_insert_of_not_mem (ρ := ρ) (i := i) (U := is.toFinset) (α := α)
                  (by simpa using hi_not)
                simpa [hb] using this
              rwa [heq]
            · have heq : setAll (assign ρ i false) is.toFinset α =
                  setAll ρ (insert i is.toFinset) α := by
                have := setAll_insert_of_not_mem (ρ := ρ) (i := i) (U := is.toFinset) (α := α)
                  (by simpa using hi_not)
                simpa [hb] using this
              rwa [heq]
          · refine Or.inl (Or.inr ⟨α, ?_, ?_⟩)
            · have heq : setAll (assign ρ i true) is.toFinset α =
                  setAll ρ (insert i is.toFinset) α := by
                have := setAll_insert_of_not_mem (ρ := ρ) (i := i) (U := is.toFinset) (α := α)
                  (by simpa using hi_not)
                simpa [hb] using this
              rwa [heq]
            · have heq : setAll (assign ρ i true) is.toFinset α =
                  setAll ρ (insert i is.toFinset) α := by
                have := setAll_insert_of_not_mem (ρ := ρ) (i := i) (U := is.toFinset) (α := α)
                  (by simpa using hi_not)
                simpa [hb] using this
              rwa [heq]

/-- The canonical decision tree of a DNF `F` under restriction `ρ`. -/
def canonicalDT : DNF n → Restriction n → DT n
  | [], _ => .leaf false
  | T :: F', ρ =>
      if falsified T ρ then canonicalDT F' ρ
      else queryBlock T ((freeLits T ρ).sort (· ≤ ·)) ρ (canonicalDT F')

/-- The canonical decision tree computes `restrictFn ρ (evalDNF F)`. -/
theorem canonicalDT_eval (F : DNF n) (ρ : Restriction n) (x : Fin n → Bool) :
    (canonicalDT F ρ).eval x = evalDNF F (apply ρ x) := by
  induction F generalizing ρ with
  | nil => simp [canonicalDT, evalDNF, DT.eval]
  | cons T F' ih =>
    simp only [canonicalDT, evalDNF, List.any_cons]
    by_cases hf : falsified T ρ
    · simp only [hf, ↓reduceIte, evalTerm_apply_of_falsified hf, Bool.false_or]
      exact ih ρ
    · simp only [hf, ↓reduceIte]
      have hnd : ((freeLits T ρ).sort (· ≤ ·)).Nodup := (freeLits T ρ).sort_nodup (· ≤ ·)
      have hto : ((freeLits T ρ).sort (· ≤ ·)).toFinset = freeLits T ρ := by
        ext i; simp
      have hfree : ∀ i ∈ (freeLits T ρ).sort (· ≤ ·), ρ i = none := by
        intro i hi
        exact (mem_freeLits.mp (by simpa using hi)).2
      rw [queryBlock_eval T _ ρ (canonicalDT F') x hnd hfree, hto]
      have happ : apply (setAll ρ (freeLits T ρ) x) x = apply ρ x :=
        setAll_apply_eq_apply (freeLits_subset_freeVars T ρ) fun _ _ => rfl
      by_cases hsat : restricts T (setAll ρ (freeLits T ρ) x)
      · simp only [hsat, ↓reduceIte]
        have hTtrue : evalTerm T (apply ρ x) = true := by
          rw [← happ]
          exact evalTerm_apply_of_restricts hsat x
        simp [hTtrue]
      · simp only [hsat, ↓reduceIte]
        have hf' : falsified T (setAll ρ (freeLits T ρ) x) :=
          falsified_of_not_restricts_setAll hf hsat
        have hTfalse : evalTerm T (apply ρ x) = false := by
          rw [← happ]
          exact evalTerm_apply_of_falsified hf' x
        rw [ih (setAll ρ (freeLits T ρ) x), happ, hTfalse, Bool.false_or]; rfl

/-! ### Razborov's inductive encoding relation and fiber bound -/

/-- Relational form of the Razborov–Beame canonical decision tree encoding for a DNF `F` and
path length `t`.  Each pair `(ρ, ρ')` records that `ρ` admits a depth-`t` canonical path whose
queried variables are rewritten to satisfy the corresponding terms, yielding `ρ'`. -/
inductive BadEncode : DNF n → ℕ → Restriction n → Restriction n → Prop
  | zero (F : DNF n) (ρ : Restriction n) : BadEncode F 0 ρ ρ
  | skip {T : Restriction n} {F' : DNF n} {t : ℕ} {ρ ρ' : Restriction n}
      (hf : falsified T ρ) (hrec : BadEncode F' (t + 1) ρ ρ') :
      BadEncode (T :: F') (t + 1) ρ ρ'
  | full {T : Restriction n} {F' : DNF n} {t : ℕ} {ρ : Restriction n} {U₀ : Finset (Fin n)}
      (hnf : ¬ falsified T ρ) (hU₀ : U₀ ⊆ freeLits T ρ) (hcard : U₀.card = t + 1) :
      BadEncode (T :: F') (t + 1) ρ (override ρ T U₀)
  | step {T : Restriction n} {F' : DNF n} {t : ℕ} {ρ ρ₁' : Restriction n} {α : Fin n → Bool}
      (hnf : ¬ falsified T ρ)
      (hpos : 1 ≤ (freeLits T ρ).card) (hlt : (freeLits T ρ).card < t + 1)
      (hnr : ¬ restricts T (setAll ρ (freeLits T ρ) α))
      (hrec : BadEncode F' (t + 1 - (freeLits T ρ).card) (setAll ρ (freeLits T ρ) α) ρ₁') :
      BadEncode (T :: F') (t + 1) ρ (override ρ₁' T (freeLits T ρ))

private lemma badEncode_properties {F : DNF n} {t : ℕ} {ρ ρ' : Restriction n}
    (h : BadEncode F t ρ ρ') : restricts ρ ρ' ∧ freeCount ρ' + t = freeCount ρ := by
  induction h with
  | zero _ ρ => exact ⟨restricts_refl ρ, by simp⟩
  | skip _ _ ih => exact ih
  | full hnf hU₀ hcard =>
    refine ⟨restricts_override_of_subset (hU₀.trans (freeLits_subset_freeVars _ _)), ?_⟩
    rw [← hcard]
    exact freeCount_override_add (hU₀.trans (freeLits_subset_freeVars _ _))
      (hU₀.trans (freeLits_subset_support _ _))
  | @step T _ t ρ ρ₁' α _ hpos hlt _ _ ih =>
    rcases ih with ⟨hr1, hc1⟩
    have hU_free := freeLits_subset_freeVars T ρ
    have hU_supp := freeLits_subset_support T ρ
    have hr : restricts ρ (override ρ₁' T (freeLits T ρ)) := by
      intro i b hρ
      by_cases hi : i ∈ freeLits T ρ
      · have := mem_freeVars.mp (hU_free hi); simp [hρ] at this
      · have hset : setAll ρ (freeLits T ρ) α i = some b := by simp [setAll, hi, hρ]
        simp [override, hi, hr1 i b hset]
    have hfv : freeVars (override ρ₁' T (freeLits T ρ)) = freeVars ρ₁' := by
      ext i
      by_cases hi : i ∈ freeLits T ρ
      · have hs : (T i).isSome = true := mem_support.mp (hU_supp hi)
        have h1ne : setAll ρ (freeLits T ρ) α i = some (α i) := by simp [setAll, hi]
        have h1' : ρ₁' i = some (α i) := hr1 i (α i) h1ne
        cases hTi : T i <;> simp [override, hi, hTi, h1'] at hs ⊢
      · simp [override, hi]
    refine ⟨hr, ?_⟩
    have hc_set := freeCount_setAll_add (α := α) hU_free
    have hfv_card : freeCount (override ρ₁' T (freeLits T ρ)) = freeCount ρ₁' := by
      simp [freeCount, hfv]
    omega

/-- Every restriction under which `canonicalDT F ρ` has depth at least `t` admits a `BadEncode`
witness. -/
private lemma exists_badEncode (F : DNF n) (t : ℕ) (ρ : Restriction n)
    (h : t ≤ (canonicalDT F ρ).depth) : ∃ ρ', BadEncode F t ρ ρ' := by
  induction F generalizing t ρ with
  | nil =>
    cases t with
    | zero => exact ⟨ρ, .zero [] ρ⟩
    | succ t => simp [canonicalDT, DT.depth] at h
  | cons T F' ih =>
    cases t with
    | zero => exact ⟨ρ, .zero (T :: F') ρ⟩
    | succ t =>
      simp only [canonicalDT] at h
      by_cases hf : falsified T ρ
      · simp only [hf, ↓reduceIte] at h
        rcases ih (t + 1) ρ h with ⟨ρ', hrec⟩
        exact ⟨ρ', .skip hf hrec⟩
      · simp only [hf, ↓reduceIte] at h
        have hnd : ((freeLits T ρ).sort (· ≤ ·)).Nodup := (freeLits T ρ).sort_nodup (· ≤ ·)
        have hlen : ((freeLits T ρ).sort (· ≤ ·)).length = (freeLits T ρ).card :=
          Finset.length_sort (· ≤ ·)
        have hto : ((freeLits T ρ).sort (· ≤ ·)).toFinset = freeLits T ρ := by ext i; simp
        rw [queryBlock_depth_ge_iff T _ ρ (canonicalDT F') (t + 1) hnd, hlen, hto] at h
        by_cases hbig : t + 1 ≤ (freeLits T ρ).card
        · rcases Finset.exists_subset_card_eq hbig with ⟨U₀, hU₀, hcard⟩
          exact ⟨override ρ T U₀, .full hf hU₀ hcard⟩
        · have hlt : (freeLits T ρ).card < t + 1 := Nat.lt_of_not_ge hbig
          rcases h with hle | ⟨α, hnr, hd⟩
          · exact absurd hle hbig
          · have hpos : 1 ≤ (freeLits T ρ).card := by
              by_contra h0
              have hemp : freeLits T ρ = ∅ := Finset.card_eq_zero.mp (by omega)
              have hset : setAll ρ (freeLits T ρ) α = ρ := by
                funext j; simp [hemp, setAll]
              rw [hset] at hnr
              exact hnr (restricts_of_not_falsified_of_freeLits_empty hf hemp)
            rcases ih (t + 1 - (freeLits T ρ).card) (setAll ρ (freeLits T ρ) α) hd with
              ⟨ρ₁', hrec⟩
            exact ⟨override ρ₁' T (freeLits T ρ), .step hf hpos hlt hnr hrec⟩

private lemma choose_le_pow (m r : ℕ) : m.choose r ≤ m ^ r := by
  induction r generalizing m with
  | zero => simp
  | succ r ih =>
    cases m with
    | zero => simp
    | succ m =>
      have h : (m + 1).choose (r + 1) * (r + 1) = (m + 1) * m.choose r :=
        (Nat.add_one_mul_choose_eq m r).symm
      have hle : (m + 1).choose (r + 1) ≤ (m + 1) * m.choose r := by
        calc (m + 1).choose (r + 1)
            ≤ (m + 1).choose (r + 1) * (r + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos r)
          _ = (m + 1) * m.choose r := h
      calc (m + 1).choose (r + 1)
          ≤ (m + 1) * m.choose r := hle
        _ ≤ (m + 1) * m ^ r := Nat.mul_le_mul_left _ (ih m)
        _ ≤ (m + 1) * (m + 1) ^ r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ m) r)
        _ = (m + 1) ^ (r + 1) := by rw [pow_succ, mul_comm]

private lemma sum_two_four_le (t : ℕ) :
    ∑ r ∈ Finset.Icc 1 t, 2 ^ r * 4 ^ (t - r) ≤ 4 ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hsplit :
        ∑ r ∈ Finset.Icc 1 (t + 1), 2 ^ r * 4 ^ (t + 1 - r) =
          2 * 4 ^ t + 2 * ∑ r ∈ Finset.Icc 1 t, 2 ^ r * 4 ^ (t - r) := by
      have hmem : 1 ∈ Finset.Icc 1 (t + 1) := Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos t⟩
      rw [← Finset.add_sum_erase _ _ hmem]
      have herase : (Finset.Icc 1 (t + 1)).erase 1 = Finset.Ioc 1 (t + 1) := by
        ext r; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_Ioc]; omega
      rw [herase]
      rw [show 2 ^ 1 * 4 ^ (t + 1 - 1) = 2 * 4 ^ t by simp]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun r _ => r - 1) ?_ ?_ ?_ ?_
      · intro r hr
        simp only [Finset.mem_Ioc, Finset.mem_Icc] at hr ⊢
        omega
      · intro r₁ hr₁ r₂ hr₂ heq
        simp only [Finset.mem_Ioc] at hr₁ hr₂
        omega
      · intro s hs
        simp only [Finset.mem_Icc] at hs
        refine ⟨s + 1, Finset.mem_Ioc.mpr (by omega), by omega⟩
      · intro r hr
        simp only [Finset.mem_Ioc] at hr
        have hr1 : r = (r - 1) + 1 := by omega
        have hsub : t + 1 - r = t - (r - 1) := by omega
        have h1 : t + 1 - r = t - (r - 1) := by omega
        rw [h1]
        conv_lhs => rw [hr1]; rw [pow_succ]
        rw [Nat.add_sub_cancel]; ring
    rw [hsplit]
    calc 2 * 4 ^ t + 2 * ∑ r ∈ Finset.Icc 1 t, 2 ^ r * 4 ^ (t - r)
        ≤ 2 * 4 ^ t + 2 * 4 ^ t := Nat.add_le_add_left (Nat.mul_le_mul_left 2 ih) _
      _ = 4 ^ (t + 1) := by rw [pow_succ]; ring

private lemma sum_two_k_four_k_le (k t : ℕ) :
    ∑ r ∈ Finset.Icc 1 t, (2 * k) ^ r * (4 * k) ^ (t - r) ≤ (4 * k) ^ t := by
  have heq : ∑ r ∈ Finset.Icc 1 t, (2 * k) ^ r * (4 * k) ^ (t - r) =
      k ^ t * ∑ r ∈ Finset.Icc 1 t, 2 ^ r * 4 ^ (t - r) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    simp only [Finset.mem_Icc] at hr
    rw [mul_pow, mul_pow]
    have hk : k ^ r * k ^ (t - r) = k ^ t := by
      rw [← pow_add]; congr 1; omega
    calc 2 ^ r * k ^ r * (4 ^ (t - r) * k ^ (t - r))
        = (k ^ r * k ^ (t - r)) * (2 ^ r * 4 ^ (t - r)) := by ring
      _ = k ^ t * (2 ^ r * 4 ^ (t - r)) := by rw [hk]
  rw [heq, mul_pow]
  calc k ^ t * ∑ r ∈ Finset.Icc 1 t, 2 ^ r * 4 ^ (t - r)
      ≤ k ^ t * 4 ^ t := Nat.mul_le_mul_left _ (sum_two_four_le t)
    _ = 4 ^ t * k ^ t := mul_comm _ _

open Classical in
/-- Fiber bound for `BadEncode`: for every width-`k` DNF `F`, target depth `t`, and image
restriction `ρ'`, at most `(4 * k) ^ t` restrictions `ρ` satisfy `BadEncode F t ρ ρ'`. -/
private lemma card_fiber_badEncode_le (F : DNF n) {k : ℕ} (hF : HasWidth F k) :
    ∀ (t : ℕ) (ρ' : Restriction n),
      (Finset.univ.filter fun ρ => BadEncode F t ρ ρ').card ≤ (4 * k) ^ t := by
  induction F with
  | nil =>
    intro t ρ'
    cases t with
    | zero =>
      calc (Finset.univ.filter fun ρ => BadEncode [] 0 ρ ρ').card
          ≤ ({ρ'} : Finset (Restriction n)).card := by
            refine Finset.card_le_card fun ρ hρ => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ
            cases hρ; simp
        _ = 1 := Finset.card_singleton _
        _ = (4 * k) ^ 0 := by simp
    | succ t =>
      have hemp : (Finset.univ.filter fun ρ => BadEncode [] (t + 1) ρ ρ') = ∅ := by
        ext ρ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        intro h; cases h
      simp [hemp]
  | cons T F' ih =>
    rcases hasWidth_cons hF with ⟨hT_w, hF'_w⟩
    intro t ρ'
    cases t with
    | zero =>
      calc (Finset.univ.filter fun ρ => BadEncode (T :: F') 0 ρ ρ').card
          ≤ ({ρ'} : Finset (Restriction n)).card := by
            refine Finset.card_le_card fun ρ hρ => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ
            cases hρ; simp
        _ = 1 := Finset.card_singleton _
        _ = (4 * k) ^ 0 := by simp
    | succ t =>
      by_cases hf' : falsified T ρ'
      · -- Only the `skip` constructor can produce a restriction `ρ'` that falsifies `T`.
        have hsub : (Finset.univ.filter fun ρ => BadEncode (T :: F') (t + 1) ρ ρ') ⊆
            (Finset.univ.filter fun ρ => BadEncode F' (t + 1) ρ ρ') := by
          intro ρ hρ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
          cases hρ with
          | skip _ hrec => exact hrec
          | @full _ _ _ _ U₀ hnf hU₀ _ =>
            exfalso
            rcases hf' with ⟨i, b, hTi, hρ'i⟩
            by_cases hi : i ∈ U₀
            · simp [override, hi, hTi] at hρ'i
            · simp [override, hi] at hρ'i
              exact hnf ⟨i, b, hTi, hρ'i⟩
          | @step _ _ _ _ _ α hnf _ _ _ hrec =>
            exfalso
            have hr_orig : restricts ρ (setAll ρ (freeLits T ρ) α) :=
              restricts_setAll_of_subset (freeLits_subset_freeVars T ρ)
            exact not_falsified_override_self hnf
              (restricts_trans hr_orig (badEncode_properties hrec).1) hf'
        exact (Finset.card_le_card hsub).trans (ih hF'_w (t + 1) ρ')
      · -- Only `full` and `step` can produce `ρ'` when `¬ falsified T ρ'`.
        let fullSet : Finset (Restriction n) :=
          ((support T).powersetCard (t + 1)).image fun U₀ => unset ρ' U₀
        let stepSet (U : Finset (Fin n)) : Finset (Restriction n) :=
          (Finset.univ : Finset ({i : Fin n // i ∈ U} → Bool)).biUnion fun αU =>
            let ρ₁' : Restriction n := fun i => if h : i ∈ U then some (αU ⟨i, h⟩) else ρ' i
            (Finset.univ.filter fun ρ₁ => BadEncode F' (t + 1 - U.card) ρ₁ ρ₁').image
              fun ρ₁ => unset ρ₁ U
        let Uset : Finset (Finset (Fin n)) :=
          (support T).powerset.filter fun U => 1 ≤ U.card ∧ U.card < t + 1
        have hsub : (Finset.univ.filter fun ρ => BadEncode (T :: F') (t + 1) ρ ρ') ⊆
            fullSet ∪ Uset.biUnion stepSet := by
          intro ρ hρ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ
          cases hρ with
          | skip hf hrec =>
            exact absurd (falsified_of_restricts hf (badEncode_properties hrec).1) hf'
          | @full _ _ _ _ U₀ _ hU₀ hcard =>
            refine Finset.mem_union_left _ ?_
            refine Finset.mem_image.mpr ⟨U₀, ?_, ?_⟩
            · exact Finset.mem_powersetCard.mpr ⟨hU₀.trans (freeLits_subset_support T ρ), hcard⟩
            · exact unset_override_of_subset (hU₀.trans (freeLits_subset_freeVars T ρ))
          | @step _ _ _ _ ρ₁' α _ hpos hlt _ hrec =>
            refine Finset.mem_union_right _ ?_
            let U := freeLits T ρ
            have hU_mem : U ∈ Uset := by
              simp only [Uset, Finset.mem_filter, Finset.mem_powerset]
              exact ⟨freeLits_subset_support T ρ, hpos, hlt⟩
            refine Finset.mem_biUnion.mpr ⟨U, hU_mem, ?_⟩
            let αU : {i : Fin n // i ∈ U} → Bool := fun i => α i.1
            refine Finset.mem_biUnion.mpr ⟨αU, Finset.mem_univ _, ?_⟩
            have hρ₁'_eq : (fun i => if h : i ∈ U then some (αU ⟨i, h⟩) else
                override ρ₁' T U i) = ρ₁' := by
              funext i
              by_cases hi : i ∈ U
              · have hset : setAll ρ U α i = some (α i) := by simp [setAll, hi]
                have := (badEncode_properties hrec).1 i (α i) hset
                simp [hi, αU, this]
              · simp [override, hi]
            refine Finset.mem_image.mpr ⟨setAll ρ U α, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rwa [hρ₁'_eq]
            · exact unset_setAll_of_subset (freeLits_subset_freeVars T ρ)
        have hfull_card : fullSet.card ≤ (2 * k) ^ (t + 1) := by
          calc fullSet.card
              ≤ ((support T).powersetCard (t + 1)).card := Finset.card_image_le
            _ = (support T).card.choose (t + 1) := Finset.card_powersetCard _ _
            _ ≤ (support T).card ^ (t + 1) := choose_le_pow _ _
            _ ≤ k ^ (t + 1) := Nat.pow_le_pow_left hT_w _
            _ ≤ (2 * k) ^ (t + 1) := Nat.pow_le_pow_left (by omega) _
        have hstep_card : (Uset.biUnion stepSet).card ≤
            ∑ r ∈ Finset.Ico 1 (t + 1), (2 * k) ^ r * (4 * k) ^ (t + 1 - r) := by
          calc (Uset.biUnion stepSet).card
              ≤ ∑ U ∈ Uset, (stepSet U).card := Finset.card_biUnion_le
            _ ≤ ∑ U ∈ Uset, 2 ^ U.card * (4 * k) ^ (t + 1 - U.card) := by
                refine Finset.sum_le_sum fun U _ => ?_
                calc (stepSet U).card
                    ≤ ∑ αU : ({i : Fin n // i ∈ U} → Bool),
                        ((Finset.univ.filter fun ρ₁ =>
                          BadEncode F' (t + 1 - U.card) ρ₁
                            (fun i => if h : i ∈ U then some (αU ⟨i, h⟩) else ρ' i)).image
                          fun ρ₁ => unset ρ₁ U).card := Finset.card_biUnion_le
                  _ ≤ ∑ _αU : ({i : Fin n // i ∈ U} → Bool), (4 * k) ^ (t + 1 - U.card) := by
                      refine Finset.sum_le_sum fun αU _ => ?_
                      exact Finset.card_image_le.trans (ih hF'_w (t + 1 - U.card) _)
                  _ = 2 ^ U.card * (4 * k) ^ (t + 1 - U.card) := by
                      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
                        Fintype.card_bool, Fintype.card_coe, smul_eq_mul]
            _ = ∑ r ∈ Finset.Ico 1 (t + 1),
                  ((support T).powersetCard r).card * (2 ^ r * (4 * k) ^ (t + 1 - r)) := by
                have hpart : Uset = (Finset.Ico 1 (t + 1)).biUnion
                    fun r => (support T).powersetCard r := by
                  ext U
                  simp only [Uset, Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
                    Finset.mem_Ico, Finset.mem_powersetCard]
                  constructor
                  · rintro ⟨hsub, h1, h2⟩; exact ⟨U.card, ⟨h1, h2⟩, hsub, rfl⟩
                  · rintro ⟨r, ⟨h1, h2⟩, hsub, rfl⟩; exact ⟨hsub, h1, h2⟩
                rw [hpart, Finset.sum_biUnion]
                · refine Finset.sum_congr rfl fun r _ => ?_
                  calc ∑ U ∈ (support T).powersetCard r, 2 ^ U.card * (4 * k) ^ (t + 1 - U.card)
                      = ∑ _U ∈ (support T).powersetCard r, 2 ^ r * (4 * k) ^ (t + 1 - r) :=
                        Finset.sum_congr rfl fun U hU => by
                          rw [(Finset.mem_powersetCard.mp hU).2]
                    _ = ((support T).powersetCard r).card * (2 ^ r * (4 * k) ^ (t + 1 - r)) := by
                        rw [Finset.sum_const, smul_eq_mul]
                · intro r₁ _ r₂ _ hne
                  show Disjoint _ _
                  rw [Finset.disjoint_left]
                  intro U h₁ h₂
                  exact hne ((Finset.mem_powersetCard.mp h₁).2.symm.trans
                    (Finset.mem_powersetCard.mp h₂).2)
            _ ≤ ∑ r ∈ Finset.Ico 1 (t + 1), (2 * k) ^ r * (4 * k) ^ (t + 1 - r) := by
                refine Finset.sum_le_sum fun r _ => ?_
                rw [Finset.card_powersetCard, ← mul_assoc]
                refine Nat.mul_le_mul_right _ ?_
                rw [mul_pow, mul_comm (2 ^ r)]
                exact Nat.mul_le_mul_right _ ((choose_le_pow _ _).trans (Nat.pow_le_pow_left hT_w r))
        have hIcc : ∑ r ∈ Finset.Icc 1 (t + 1), (2 * k) ^ r * (4 * k) ^ (t + 1 - r) =
            (∑ r ∈ Finset.Ico 1 (t + 1), (2 * k) ^ r * (4 * k) ^ (t + 1 - r)) +
              (2 * k) ^ (t + 1) := by
          have hmem : t + 1 ∈ Finset.Icc 1 (t + 1) := Finset.mem_Icc.mpr ⟨Nat.succ_pos t, le_rfl⟩
          rw [← Finset.sum_erase_add _ _ hmem]
          congr 1
          · congr 1
            ext r
            simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_Ico]
            omega
          · simp
        calc (Finset.univ.filter fun ρ => BadEncode (T :: F') (t + 1) ρ ρ').card
            ≤ (fullSet ∪ Uset.biUnion stepSet).card := Finset.card_le_card hsub
          _ ≤ fullSet.card + (Uset.biUnion stepSet).card := Finset.card_union_le _ _
          _ ≤ (2 * k) ^ (t + 1) +
                ∑ r ∈ Finset.Ico 1 (t + 1), (2 * k) ^ r * (4 * k) ^ (t + 1 - r) :=
              Nat.add_le_add hfull_card hstep_card
          _ = ∑ r ∈ Finset.Icc 1 (t + 1), (2 * k) ^ r * (4 * k) ^ (t + 1 - r) := by
              rw [hIcc, add_comm]
          _ ≤ (4 * k) ^ (t + 1) := sum_two_k_four_k_le k (t + 1)

/-! ### Håstad's switching lemma (counting and probability forms) -/

/-- **Håstad's switching lemma (counting form, Razborov–Beame proof).**
For any width-`k` DNF `F`, base restriction `ρ₀`, free count `ℓ`, and depth threshold `t`, the
number of extensions `ρ ∈ restrictsSet ρ₀ ℓ` whose canonical decision tree has depth at least `t`
is at most `(4 * k) ^ t * |restrictsSet ρ₀ (ℓ - t)|` (and `0` when `ℓ < t`). -/
theorem hastad_switching_counting (F : DNF n) (ρ₀ : Restriction n) {k ℓ t : ℕ}
    (hF : HasWidth F k) :
    ((restrictsSet ρ₀ ℓ).filter fun ρ => t ≤ (canonicalDT F ρ).depth).card ≤
      (4 * k) ^ t * (restrictsSet ρ₀ (ℓ - t)).card := by
  classical
  let bad := (restrictsSet ρ₀ ℓ).filter fun ρ => t ≤ (canonicalDT F ρ).depth
  let good := restrictsSet ρ₀ (ℓ - t)
  have hsub : bad ⊆ good.biUnion fun ρ' => Finset.univ.filter fun ρ => BadEncode F t ρ ρ' := by
    intro ρ hρ
    simp only [bad, Finset.mem_filter, mem_restrictsSet] at hρ
    rcases exists_badEncode F t ρ hρ.2 with ⟨ρ', henc⟩
    rcases badEncode_properties henc with ⟨hr, hc⟩
    refine Finset.mem_biUnion.mpr ⟨ρ', ?_, ?_⟩
    · simp only [good, mem_restrictsSet]
      exact ⟨restricts_trans hρ.1.1 hr, by omega⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact henc
  calc bad.card
      ≤ (good.biUnion fun ρ' => Finset.univ.filter fun ρ => BadEncode F t ρ ρ').card :=
        Finset.card_le_card hsub
    _ ≤ ∑ ρ' ∈ good, (Finset.univ.filter fun ρ => BadEncode F t ρ ρ').card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _ρ' ∈ good, (4 * k) ^ t :=
        Finset.sum_le_sum fun ρ' _ => card_fiber_badEncode_le F hF t ρ'
    _ = (4 * k) ^ t * good.card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Counting form of Håstad's switching lemma for width-`k` CNFs (by De Morgan duality). -/
theorem hastad_switching_counting_cnf (G : CNF n) (ρ₀ : Restriction n) {k ℓ t : ℕ}
    (hG : HasWidth G k) :
    ((restrictsSet ρ₀ ℓ).filter fun ρ => t ≤ (canonicalDT (dualDNF G) ρ).depth).card ≤
      (4 * k) ^ t * (restrictsSet ρ₀ (ℓ - t)).card :=
  hastad_switching_counting (dualDNF G) ρ₀ (hasWidth_dualDNF hG)

/-- Combined natural-number switching bound against `restrictsSet ρ₀ ℓ`:
`bad * (m - ℓ + 1) ^ t ≤ (8 * k * ℓ) ^ t * |restrictsSet ρ₀ ℓ|` where `m = freeCount ρ₀`. -/
theorem hastad_switching_nat_bound (F : DNF n) (ρ₀ : Restriction n) {k ℓ t : ℕ}
    (hF : HasWidth F k) (hℓ : ℓ ≤ freeCount ρ₀) :
    ((restrictsSet ρ₀ ℓ).filter fun ρ => t ≤ (canonicalDT F ρ).depth).card *
        (freeCount ρ₀ - ℓ + 1) ^ t ≤
      (8 * k * ℓ) ^ t * (restrictsSet ρ₀ ℓ).card := by
  by_cases ht : t ≤ ℓ
  · calc ((restrictsSet ρ₀ ℓ).filter fun ρ => t ≤ (canonicalDT F ρ).depth).card *
            (freeCount ρ₀ - ℓ + 1) ^ t
        ≤ (4 * k) ^ t * (restrictsSet ρ₀ (ℓ - t)).card * (freeCount ρ₀ - ℓ + 1) ^ t :=
          Nat.mul_le_mul_right _ (hastad_switching_counting F ρ₀ hF)
      _ = (4 * k) ^ t * ((restrictsSet ρ₀ (ℓ - t)).card * (freeCount ρ₀ - ℓ + 1) ^ t) := by
          ring
      _ ≤ (4 * k) ^ t * ((restrictsSet ρ₀ ℓ).card * (2 * ℓ) ^ t) :=
          Nat.mul_le_mul_left _ (card_restrictsSet_sub_mul_le ρ₀ ht hℓ)
      _ = (8 * k * ℓ) ^ t * (restrictsSet ρ₀ ℓ).card := by
          have h24 : (4 : ℕ) ^ t * 2 ^ t = 8 ^ t := by rw [← mul_pow]; norm_num
          simp only [mul_pow]
          calc 4 ^ t * k ^ t * ((restrictsSet ρ₀ ℓ).card * (2 ^ t * ℓ ^ t))
              = (4 ^ t * 2 ^ t) * k ^ t * ℓ ^ t * (restrictsSet ρ₀ ℓ).card := by ring
            _ = 8 ^ t * k ^ t * ℓ ^ t * (restrictsSet ρ₀ ℓ).card := by rw [h24]
  · have hemp : ((restrictsSet ρ₀ ℓ).filter fun ρ => t ≤ (canonicalDT F ρ).depth) = ∅ := by
      ext ρ
      simp only [Finset.mem_filter, mem_restrictsSet, Finset.notMem_empty, iff_false]
      rintro ⟨⟨_, hc⟩, hdep⟩
      rcases exists_badEncode F t ρ hdep with ⟨ρ', henc⟩
      have := (badEncode_properties henc).2
      omega
    simp [hemp]

/-- **Håstad's switching lemma (relative probability form).**
For any width-`k` DNF `F`, base restriction `ρ₀` with `m = freeCount ρ₀ ≥ 1`, `ℓ ≤ m`, and `t`,
the fraction of extensions `ρ ∈ restrictsSet ρ₀ ℓ` with `(canonicalDT F ρ).depth ≥ t` is at most
`(10 * k * ℓ / m) ^ t`. -/
theorem hastad_switching_lemma_relative (F : DNF n) (ρ₀ : Restriction n) {k ℓ t : ℕ}
    (hF : HasWidth F k) (hm : 1 ≤ freeCount ρ₀) (hℓ : ℓ ≤ freeCount ρ₀) :
    (((restrictsSet ρ₀ ℓ).filter fun ρ => t ≤ (canonicalDT F ρ).depth).card : ℝ) /
        ((restrictsSet ρ₀ ℓ).card : ℝ) ≤
      ((10 * k * ℓ : ℝ) / (freeCount ρ₀ : ℝ)) ^ t := by
  set m := freeCount ρ₀ with hm_def
  set total := (restrictsSet ρ₀ ℓ).card
  set bad := ((restrictsSet ρ₀ ℓ).filter fun ρ => t ≤ (canonicalDT F ρ).depth).card
  have htotal_pos : (0 : ℝ) < total :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (restrictsSet_nonempty hℓ))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hbad_le : bad ≤ total := Finset.card_filter_le _ _
  have hprob_le_one : (bad : ℝ) / total ≤ 1 := (div_le_one htotal_pos).mpr (Nat.cast_le.mpr hbad_le)
  by_cases hlarge : m ≤ 10 * k * ℓ
  · have hbase : (1 : ℝ) ≤ (10 * k * ℓ : ℝ) / m := by
      rw [le_div_iff₀ hm_pos, one_mul]
      exact_mod_cast hlarge
    exact hprob_le_one.trans (one_le_pow₀ hbase)
  · have hsmall : 10 * k * ℓ < m := Nat.lt_of_not_ge hlarge
    have hnat := hastad_switching_nat_bound F ρ₀ hF hℓ (t := t)
    rw [← hm_def] at hnat
    have hden_pos : (0 : ℝ) < (m - ℓ + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hstep1 : (bad : ℝ) / total ≤ ((8 * k * ℓ : ℝ) / ((m - ℓ + 1 : ℕ) : ℝ)) ^ t := by
      rw [div_pow, div_le_div_iff₀ htotal_pos (pow_pos hden_pos t)]
      exact_mod_cast hnat
    refine hstep1.trans (pow_le_pow_left₀ (by positivity) ?_ t)
    cases k with
    | zero => simp
    | succ k' =>
      have hℓ10 : 10 * ℓ ≤ m := by
        calc 10 * ℓ ≤ 10 * (k' + 1) * ℓ := Nat.mul_le_mul_right ℓ (Nat.le_mul_of_pos_right 10 (Nat.succ_pos k'))
          _ ≤ m := hsmall.le
      rw [div_le_div_iff₀ hden_pos hm_pos]
      have hcast : (8 * (k' + 1) * ℓ : ℕ) * m ≤ (10 * (k' + 1) * ℓ : ℕ) * (m - ℓ + 1) := by
        calc 8 * (k' + 1) * ℓ * m
            = (k' + 1) * ℓ * (8 * m) := by ring
          _ ≤ (k' + 1) * ℓ * (10 * (m - ℓ + 1)) := Nat.mul_le_mul_left _ (by omega)
          _ = 10 * (k' + 1) * ℓ * (m - ℓ + 1) := by ring
      exact_mod_cast hcast

/-- **Håstad's switching lemma (probability form on $R(n, s)$).**
For any width-`k` DNF `F`, `n ≥ 1`, `s ≤ n`, and `t : ℕ`,
$$|\{\rho \in R(n, s) \mid \mathrm{depth}(\mathrm{canonicalDT}(F, \rho)) \ge t\}| / |R(n, s)|
  \le (10 k s / n)^t.$$ -/
theorem hastad_switching_lemma (F : DNF n) {k s t : ℕ}
    (hF : HasWidth F k) (hn : 1 ≤ n) (hs : s ≤ n) :
    (((restrictSet n s).filter fun ρ => t ≤ (canonicalDT F ρ).depth).card : ℝ) /
        ((restrictSet n s).card : ℝ) ≤
      ((10 * k * s : ℝ) / (n : ℝ)) ^ t := by
  have hf : freeCount (fun _ : Fin n => (none : Option Bool)) = n := by
    simp [freeCount, freeVars]
  rw [restrictSet_eq_restrictsSet]
  have h := hastad_switching_lemma_relative F (fun _ => none) hF (hf.symm ▸ hn) (hf.symm ▸ hs) (t := t)
  rwa [hf] at h

/-- Probability form of Håstad's switching lemma for width-`k` CNFs on $R(n, s)$. -/
theorem hastad_switching_lemma_cnf (G : CNF n) {k s t : ℕ}
    (hG : HasWidth G k) (hn : 1 ≤ n) (hs : s ≤ n) :
    (((restrictSet n s).filter fun ρ => t ≤ (canonicalDT (dualDNF G) ρ).depth).card : ℝ) /
        ((restrictSet n s).card : ℝ) ≤
      ((10 * k * s : ℝ) / (n : ℝ)) ^ t :=
  hastad_switching_lemma (dualDNF G) (hasWidth_dualDNF hG) hn hs

end TruthMines.Core.Complexity.SwitchingLemma
