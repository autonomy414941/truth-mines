module

public import TruthMines.Results.CyclicAbelianPowers.PeriodReflection

/-!
# The Abelian 4-Free Morphism `τ : 0 ↦ 0100, 1 ↦ 011` and Factor Balance Bounds

Establishes three foundational ingredients for our cyclic abelian 6-power avoidance construction:

1. **Abelian 4-freeness of `τ` via mod-5 invariance**:
   Every proper prefix `p` of `τ(0) = 0100` or `τ(1) = 011` satisfies
   `(count₀ p, |p|) ∈ {(0,0), (1,1), (1,2), (2,3)}`, so `3 · count₀ p - |p| ∈ {0, 1, 2, 3}` omits
   the residue class `4 (mod 5)`, while `3 · count₀(τ u) - |τ u| = 5 · count₀ u` and
   `2 · |τ u| - count₀(τ u) = 5 · |u|`. Consequently, any 5-term Parikh arithmetic progression of
   boundary cuts in `τ(w)` collapses modulo `5` to a single prefix class and lifts to an abelian
   `4`-power in `w`. By induction, `τ^t(0)` (and its reversed complement) is abelian `4`-free for
   all `t ∈ ℕ`.
2. **Two-block `τ^5` factor coverage**:
   Because `|τ^5(0)| = 725 ≥ 450` and `|τ^5(1)| = 450`, every contiguous subword of `τ^t(0)`
   (`t ≥ 5`) of length `≤ 451` is a contiguous subword of one of the four two-block words
   `τ^5(00), τ^5(01), τ^5(10), τ^5(11)`.
3. **Uniform factor discrepancy bounds (`Δ(u) = 2 · count₀ u - |u|`)**:
   Certified on the four `τ^5` pair words via a balanced binary segment tree (`SegTree`) and
   extended to arbitrary lengths by splitting off length-`29` blocks:
   - `Δ(u) ≥ -3` for every factor `u` of `τ^t(0)` (`t ≥ 5`);
   - `|Δ(u)| ≤ 12` for `|u| ≤ 28`;
   - `Δ(u) ≥ 1` for `|u| ≥ 29`;
   - `Δ(u) ≥ 6` for `|u| ≥ 64`;
   - `Δ(u) ≥ 8` for `|u| ≥ 78`;
   - `Δ(u) ≥ 10` for `|u| ≥ 86`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.CyclicAbelianPowers

/-! ## Morphism `τ`, Reversed Complement, Discrepancy `Δ`, and Contiguous Subwords -/

/-- Image of a single bit under `τ : 0 ↦ 0100, 1 ↦ 011` (`false = 0`, `true = 1`). -/
def tauChar : Bool → List Bool
  | false => [false, true, false, false]
  | true  => [false, true, true]

/-- Morphism extension `τ : {0, 1}^* → {0, 1}^*`. -/
def tau (w : List Bool) : List Bool :=
  w.flatMap tauChar

/-- `t`-fold iterate `τ^t(w)`. -/
def tauIter : Nat → List Bool → List Bool
  | 0, w => w
  | t + 1, w => tau (tauIter t w)

theorem tau_append (u v : List Bool) : tau (u ++ v) = tau u ++ tau v := by
  simp [tau, List.flatMap_append]

theorem tauIter_add :
    ∀ (t₁ t₂ : Nat) (w : List Bool),
      tauIter (t₁ + t₂) w = tauIter t₁ (tauIter t₂ w)
  | 0, t₂, w => by simp [tauIter]
  | t₁ + 1, t₂, w => by
      have h : t₁ + 1 + t₂ = (t₁ + t₂) + 1 := by omega
      rw [h]
      simp [tauIter, tauIter_add t₁ t₂ w]

theorem tauIter_flatMap :
    ∀ (t : Nat) (w : List Bool),
      tauIter t w = w.flatMap (fun b => tauIter t [b])
  | 0, w => by
      induction w with
      | nil => rfl
      | cons b bs ih =>
          simp only [tauIter, List.flatMap_cons, List.singleton_append]
          exact congrArg (b :: ·) ih
  | t + 1, w => by
      simp only [tauIter]
      rw [tauIter_flatMap t w]
      induction w with
      | nil => rfl
      | cons b bs ih =>
          simp only [List.flatMap_cons, tau_append, ih]

/-- Reversed bitwise complement `w̄ = rev(h(w))`. -/
def revComp (w : List Bool) : List Bool :=
  w.reverse.map (!·)

@[simp]
theorem length_revComp (w : List Bool) : (revComp w).length = w.length := by
  simp [revComp]

theorem revComp_append (u v : List Bool) :
    revComp (u ++ v) = revComp v ++ revComp u := by
  simp [revComp, List.reverse_append, List.map_append]

@[simp]
theorem revComp_revComp (w : List Bool) : revComp (revComp w) = w := by
  unfold revComp
  rw [← List.map_reverse, List.reverse_reverse, List.map_map]
  have hnot : ((fun x : Bool => !x) ∘ fun x : Bool => !x) = id := by
    funext b; cases b <;> rfl
  rw [hnot, List.map_id]

theorem count_false_map_not :
    ∀ w : List Bool, (w.map (!·)).count false = w.length - w.count false
  | [] => rfl
  | false :: ws => by
      simp only [List.map_cons, Bool.not_false, List.length_cons]
      rw [List.count_cons_of_ne (by decide), List.count_cons_self, count_false_map_not ws]
      have hle : ws.count false ≤ ws.length := List.count_le_length
      omega
  | true :: ws => by
      simp only [List.map_cons, Bool.not_true, List.length_cons]
      rw [List.count_cons_self, List.count_cons_of_ne (by decide), count_false_map_not ws]
      have hle : ws.count false ≤ ws.length := List.count_le_length
      omega

theorem count_false_revComp (w : List Bool) :
    (revComp w).count false = w.length - w.count false := by
  unfold revComp
  rw [count_false_map_not, List.length_reverse, List.count_reverse]

/-- Signed zero-minus-one discrepancy `Δ(w) = |w|₀ - |w|₁ = 2 · |w|₀ - |w|`. -/
def delta (w : List Bool) : Int :=
  2 * (w.count false : Int) - (w.length : Int)

theorem delta_append (u v : List Bool) : delta (u ++ v) = delta u + delta v := by
  unfold delta
  rw [List.count_append, List.length_append]
  omega

theorem delta_revComp (w : List Bool) : delta (revComp w) = - delta w := by
  unfold delta
  rw [count_false_revComp, length_revComp]
  have hle : w.count false ≤ w.length := List.count_le_length
  omega

/-- Index-based contiguous subword (factor) relation. -/
def IsSubword {α : Type} (u w : List α) : Prop :=
  ∃ i : Nat, i + u.length ≤ w.length ∧ (w.drop i).take u.length = u

theorem isSubword_refl {α : Type} (w : List α) : IsSubword w w :=
  ⟨0, by simp, by simp⟩

theorem isSubword_drop_take {α : Type} (w : List α) (i len : Nat) (h : i + len ≤ w.length) :
    IsSubword ((w.drop i).take len) w := by
  refine ⟨i, ?_, ?_⟩
  · simp; omega
  · have hlen : ((w.drop i).take len).length = len := by simp; omega
    rw [hlen]

theorem drop_take_drop_take {α : Type} (w : List α) (i₁ len₁ i₂ len₂ : Nat)
    (h₂ : i₂ + len₂ ≤ len₁) :
    (((w.drop i₁).take len₁).drop i₂).take len₂ = (w.drop (i₁ + i₂)).take len₂ := by
  rw [List.drop_take, List.drop_drop, List.take_take]
  have hm : min len₂ (len₁ - i₂) = len₂ := by omega
  rw [hm]

theorem IsSubword.trans {α : Type} {u v w : List α} (h₁ : IsSubword u v) (h₂ : IsSubword v w) :
    IsSubword u w := by
  rcases h₁ with ⟨i₂, hlen₂, htake₂⟩
  rcases h₂ with ⟨i₁, hlen₁, htake₁⟩
  refine ⟨i₁ + i₂, by omega, ?_⟩
  have hdt := drop_take_drop_take w i₁ v.length i₂ u.length hlen₂
  rw [htake₁, htake₂] at hdt
  exact hdt.symm

theorem isSubword_append_left {α : Type} {u w₁ : List α} (w₂ : List α) (h : IsSubword u w₁) :
    IsSubword u (w₁ ++ w₂) := by
  rcases h with ⟨i, hlen, htake⟩
  refine ⟨i, by simp; omega, ?_⟩
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
  exact htake

theorem isSubword_append_right {α : Type} (w₁ : List α) {u w₂ : List α} (h : IsSubword u w₂) :
    IsSubword u (w₁ ++ w₂) := by
  rcases h with ⟨i, hlen, htake⟩
  refine ⟨w₁.length + i, by simp; omega, ?_⟩
  have hd : (w₁ ++ w₂).drop (w₁.length + i) = w₂.drop i := by
    rw [List.drop_append]
    simp
  rw [hd, htake]

theorem reverse_drop_take {α : Type} (w : List α) (i len : Nat) (h : i + len ≤ w.length) :
    ((w.drop i).take len).reverse = (w.reverse.drop (w.length - (i + len))).take len := by
  apply List.ext_getElem
  · simp; omega
  · intro j hj1 hj2
    have hj : j < len := by simp at hj2; omega
    simp only [List.getElem_reverse, List.length_take, List.length_drop,
      List.getElem_take, List.getElem_drop]
    congr 1
    omega

theorem isSubword_revComp_iff {u w : List Bool} :
    IsSubword u (revComp w) ↔ IsSubword (revComp u) w := by
  have fwd : ∀ {a b : List Bool}, IsSubword a b → IsSubword (revComp a) (revComp b) := by
    intro a b ⟨i, hlen, htake⟩
    refine ⟨b.length - (i + a.length), by simp; omega, ?_⟩
    have hl : (revComp a).length = a.length := length_revComp a
    rw [hl]
    unfold revComp
    rw [← List.map_drop, ← List.map_take, ← reverse_drop_take b i a.length hlen, htake]
  constructor
  · intro h
    have h' := fwd h
    rwa [revComp_revComp] at h'
  · intro h
    have h' := fwd h
    rwa [revComp_revComp] at h'

theorem isSubword_take {α : Type} {u w : List α} (k : Nat) (hk : k ≤ u.length)
    (h : IsSubword u w) :
    IsSubword (u.take k) w :=
  IsSubword.trans (by simpa using isSubword_drop_take u 0 k (by omega)) h

theorem isSubword_drop {α : Type} {u w : List α} (k : Nat) (hk : k ≤ u.length)
    (h : IsSubword u w) :
    IsSubword (u.drop k) w := by
  have hd : u.drop k = (u.drop k).take (u.length - k) := by simp
  rw [hd]
  exact IsSubword.trans (isSubword_drop_take u k (u.length - k) (by omega)) h

/-- Contiguous abelian `N`-power occurrence inside a finite binary word `w`. -/
def HasAbelianPowerSubword (N : Nat) (w : List Bool) : Prop :=
  ∃ (m start : Nat), 1 ≤ m ∧ start + N * m ≤ w.length ∧
    ∀ j : Nat, j < N →
      ((w.drop (start + j * m)).take m).count false = ((w.drop start).take m).count false

theorem hasAbelianPowerSubword_mono_exponent {N₁ N₂ : Nat} {w : List Bool}
    (hle : N₁ ≤ N₂) (h : HasAbelianPowerSubword N₂ w) :
    HasAbelianPowerSubword N₁ w := by
  rcases h with ⟨m, start, hm, hbound, hall⟩
  have hmul : N₁ * m ≤ N₂ * m := Nat.mul_le_mul_right m hle
  exact ⟨m, start, hm, by omega, fun j hj => hall j (Nat.lt_of_lt_of_le hj hle)⟩

theorem hasAbelianPowerSubword_of_isSubword {N : Nat} {u w : List Bool}
    (hsub : IsSubword u w) (hpow : HasAbelianPowerSubword N u) :
    HasAbelianPowerSubword N w := by
  rcases hsub with ⟨i, hilen, htake⟩
  rcases hpow with ⟨m, start, hm, hbound, hall⟩
  refine ⟨m, i + start, hm, by omega, fun j hj => ?_⟩
  have hj_le : start + j * m + m ≤ u.length := by
    have h1 : (j + 1) * m ≤ N * m := Nat.mul_le_mul_right m (by omega)
    rw [Nat.succ_mul] at h1
    omega
  have h0_le : start + m ≤ u.length := by
    have h1 : 1 * m ≤ N * m := Nat.mul_le_mul_right m (by omega)
    omega
  have h1 := drop_take_drop_take w i u.length (start + j * m) m hj_le
  have h2 := drop_take_drop_take w i u.length start m h0_le
  rw [htake] at h1 h2
  have hassoc : i + start + j * m = i + (start + j * m) := by omega
  rw [hassoc, ← h1, ← h2]
  exact hall j hj

/-! ## Proof That `τ` Is Abelian 4-Free via Mod-5 Invariance -/

theorem tau_count_false :
    ∀ u : List Bool, (tau u).count false = 2 * u.count false + u.length
  | [] => rfl
  | false :: us => by
      simp only [tau, List.flatMap_cons, List.count_append, List.length_cons]
      have h0 : (tauChar false).count false = 3 := by decide
      have h1 : (false :: us).count false = us.count false + 1 := List.count_cons_self
      rw [h0, h1]
      have ih := tau_count_false us
      unfold tau at ih
      omega
  | true :: us => by
      simp only [tau, List.flatMap_cons, List.count_append, List.length_cons]
      have h0 : (tauChar true).count false = 1 := by decide
      have h1 : (true :: us).count false = us.count false := List.count_cons_of_ne (by decide)
      rw [h0, h1]
      have ih := tau_count_false us
      unfold tau at ih
      omega

theorem tau_length :
    ∀ u : List Bool, (tau u).length = u.count false + 3 * u.length
  | [] => rfl
  | false :: us => by
      simp only [tau, List.flatMap_cons, List.length_append, List.length_cons]
      have h0 : (tauChar false).length = 4 := rfl
      have h1 : (false :: us).count false = us.count false + 1 := List.count_cons_self
      rw [h0, h1]
      have ih := tau_length us
      unfold tau at ih
      omega
  | true :: us => by
      simp only [tau, List.flatMap_cons, List.length_append, List.length_cons]
      have h0 : (tauChar true).length = 3 := rfl
      have h1 : (true :: us).count false = us.count false := List.count_cons_of_ne (by decide)
      rw [h0, h1]
      have ih := tau_length us
      unfold tau at ih
      omega

/-- Valid proper-prefix `(count₀, length)` pairs for `τ(0) = 0100` and `τ(1) = 011`. -/
def IsTauPrefixPair (c0 len : Nat) : Prop :=
  (c0 = 0 ∧ len = 0) ∨ (c0 = 1 ∧ len = 1) ∨ (c0 = 1 ∧ len = 2) ∨ (c0 = 2 ∧ len = 3)

theorem tauChar_take_pair (b : Bool) (r : Nat) (hr : r < (tauChar b).length) :
    IsTauPrefixPair (((tauChar b).take r).count false) (((tauChar b).take r).length) := by
  cases b
  · have hr4 : r < 4 := hr
    match r, hr4 with
    | 0, _ => exact Or.inl ⟨by decide, by decide⟩
    | 1, _ => exact Or.inr (Or.inl ⟨by decide, by decide⟩)
    | 2, _ => exact Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩))
    | 3, _ => exact Or.inr (Or.inr (Or.inr ⟨by decide, by decide⟩))
  · have hr3 : r < 3 := hr
    match r, hr3 with
    | 0, _ => exact Or.inl ⟨by decide, by decide⟩
    | 1, _ => exact Or.inr (Or.inl ⟨by decide, by decide⟩)
    | 2, _ => exact Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩))

theorem tau_take_decomp :
    ∀ (w : List Bool) (pos : Nat),
      pos ≤ (tau w).length →
      ∃ (idx : Nat) (p : List Bool),
        idx ≤ w.length ∧
        (tau w).take pos = tau (w.take idx) ++ p ∧
        IsTauPrefixPair (p.count false) p.length
  | [], pos, hpos => by
      have hp0 : pos = 0 := by simp [tau] at hpos; omega
      subst hp0
      exact ⟨0, [], Nat.le_refl 0, by simp [tau], Or.inl ⟨rfl, rfl⟩⟩
  | b :: bs, pos, hpos => by
      by_cases hlt : pos < (tauChar b).length
      · refine ⟨0, (tauChar b).take pos, Nat.zero_le _, ?_, tauChar_take_pair b pos hlt⟩
        simp only [tau, List.flatMap_cons, List.take_zero]
        rw [List.take_append_of_le_length (by omega)]
        simp
      · have hge : (tauChar b).length ≤ pos := Nat.le_of_not_lt hlt
        have hpos' : pos - (tauChar b).length ≤ (tau bs).length := by
          unfold tau at hpos ⊢
          simp only [List.flatMap_cons, List.length_append] at hpos
          omega
        rcases tau_take_decomp bs (pos - (tauChar b).length) hpos' with ⟨idx, p, hidx, htake, hpair⟩
        refine ⟨idx + 1, p, by simp; omega, ?_, hpair⟩
        simp only [tau, List.flatMap_cons, List.take_succ_cons] at htake ⊢
        rw [List.take_append, htake]
        have htfull : (tauChar b).take pos = tauChar b := List.take_of_length_le hge
        rw [htfull, List.append_assoc]

theorem isTauPrefixPair_residue {c0 len : Nat} (h : IsTauPrefixPair c0 len) :
    0 ≤ 3 * (c0 : Int) - (len : Int) ∧ 3 * (c0 : Int) - (len : Int) ≤ 3 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

theorem isTauPrefixPair_inj {c0 len c0' len' : Nat}
    (h1 : IsTauPrefixPair c0 len) (h2 : IsTauPrefixPair c0' len')
    (heq : 3 * (c0 : Int) - (len : Int) = 3 * (c0' : Int) - (len' : Int)) :
    c0 = c0' ∧ len = len' := by
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  omega

/-- Any 5-term integer arithmetic progression `s + j · d = 5 · q_j + r_j` (`j = 0..4`) with
remainders `0 ≤ r_j ≤ 3` has `5 ∣ d` and `r₀ = r₁ = r₂ = r₃ = r₄`. -/
theorem ap5_five_div_and_eq_rem (s d q0 q1 q2 q3 q4 r0 r1 r2 r3 r4 : Int)
    (he0 : s = 5 * q0 + r0)
    (he1 : s + d = 5 * q1 + r1)
    (he2 : s + 2 * d = 5 * q2 + r2)
    (he3 : s + 3 * d = 5 * q3 + r3)
    (he4 : s + 4 * d = 5 * q4 + r4)
    (hr0 : 0 ≤ r0 ∧ r0 ≤ 3)
    (hr1 : 0 ≤ r1 ∧ r1 ≤ 3)
    (hr2 : 0 ≤ r2 ∧ r2 ≤ 3)
    (hr3 : 0 ≤ r3 ∧ r3 ≤ 3)
    (hr4 : 0 ≤ r4 ∧ r4 ≤ 3) :
    r1 = r0 ∧ r2 = r0 ∧ r3 = r0 ∧ r4 = r0 := by
  -- Express d % 5 ∈ {0, 1, 2, 3, 4} explicitly so linear arithmetic closes every branch
  have hd_cases : d % 5 = 0 ∨ d % 5 = 1 ∨ d % 5 = 2 ∨ d % 5 = 3 ∨ d % 5 = 4 := by omega
  rcases hd_cases with hd | hd | hd | hd | hd <;> omega

/-- **Theorem (`τ` is abelian 4-free)**:
If `τ(w)` contains an abelian `4`-power as a contiguous subword, then `w` contains an abelian
`4`-power as a contiguous subword. -/
theorem tau_abelianFourFree (w : List Bool) (hpow : HasAbelianPowerSubword 4 (tau w)) :
    HasAbelianPowerSubword 4 w := by
  rcases hpow with ⟨m, start, hm, hbound, hall⟩
  have hpos_le : ∀ j, j ≤ 4 → start + j * m ≤ (tau w).length := by
    intro j hj
    have hmul : j * m ≤ 4 * m := Nat.mul_le_mul_right m hj
    omega
  set d0 : Nat := (((tau w).drop start).take m).count false
  have hC0_step : ∀ j, j < 4 →
      (((tau w).take (start + (j + 1) * m)).count false) =
        (((tau w).take (start + j * m)).count false) + d0 := by
    intro j hj
    have hle_tw : (start + j * m) + m ≤ (tau w).length := by
      have h2 := hpos_le (j + 1) (by omega)
      rw [Nat.succ_mul, ← Nat.add_assoc] at h2
      exact h2
    have h1 : start + (j + 1) * m = (start + j * m) + m := by rw [Nat.succ_mul, Nat.add_assoc]
    rw [h1]
    have htake_split : (tau w).take ((start + j * m) + m) =
        (tau w).take (start + j * m) ++ (((tau w).drop (start + j * m)).take m) := by
      conv_lhs => rw [← List.take_append_drop (start + j * m) (tau w), List.take_append]
      have ht1 : ((tau w).take (start + j * m)).length = start + j * m := by simp; omega
      rw [ht1, List.take_of_length_le (by rw [ht1]; omega)]
      congr 2; omega
    rw [htake_split, List.count_append, hall j hj]
  have hCut : ∀ j : Nat, j ≤ 4 →
      ∃ (idx : Nat) (c0p lenp : Nat),
        idx ≤ w.length ∧
        IsTauPrefixPair c0p lenp ∧
        (((tau w).take (start + j * m)).count false) =
          2 * (w.take idx).count false + idx + c0p ∧
        start + j * m = (w.take idx).count false + 3 * idx + lenp := by
    intro j hj
    rcases tau_take_decomp w (start + j * m) (hpos_le j hj) with ⟨idx, p, hidx, htake, hpair⟩
    refine ⟨idx, p.count false, p.length, hidx, hpair, ?_, ?_⟩
    · have hc := congrArg (fun l => l.count false) htake
      rw [List.count_append, tau_count_false] at hc
      have hwt : (w.take idx).length = idx := by simp [hidx]
      rw [hwt] at hc
      exact hc
    · have hl := congrArg List.length htake
      have hlt : ((tau w).take (start + j * m)).length = start + j * m := by
        simp [hpos_le j hj]
      have hwt : (w.take idx).length = idx := by simp [hidx]
      rw [hlt, List.length_append, tau_length, hwt] at hl
      exact hl
  rcases hCut 0 (by decide) with ⟨idx0, c0p0, lenp0, hidx0, hp0, hcnt0, hlen0⟩
  rcases hCut 1 (by decide) with ⟨idx1, c0p1, lenp1, hidx1, hp1, hcnt1, hlen1⟩
  rcases hCut 2 (by decide) with ⟨idx2, c0p2, lenp2, hidx2, hp2, hcnt2, hlen2⟩
  rcases hCut 3 (by decide) with ⟨idx3, c0p3, lenp3, hidx3, hp3, hcnt3, hlen3⟩
  rcases hCut 4 (by decide) with ⟨idx4, c0p4, lenp4, hidx4, hp4, hcnt4, hlen4⟩
  have hst0 := hC0_step 0 (by decide)
  have hst1 := hC0_step 1 (by decide)
  have hst2 := hC0_step 2 (by decide)
  have hst3 := hC0_step 3 (by decide)
  generalize hC00 : (((tau w).take (start + 0 * m)).count false) = C00 at hst0 hcnt0
  generalize hC01 : (((tau w).take (start + 1 * m)).count false) = C01 at hst0 hst1 hcnt1
  generalize hC02 : (((tau w).take (start + 2 * m)).count false) = C02 at hst1 hst2 hcnt2
  generalize hC03 : (((tau w).take (start + 3 * m)).count false) = C03 at hst2 hst3 hcnt3
  generalize hC04 : (((tau w).take (start + 4 * m)).count false) = C04 at hst3 hcnt4
  generalize hw0 : (w.take idx0).count false = z0 at hcnt0 hlen0
  generalize hw1 : (w.take idx1).count false = z1 at hcnt1 hlen1
  generalize hw2 : (w.take idx2).count false = z2 at hcnt2 hlen2
  generalize hw3 : (w.take idx3).count false = z3 at hcnt3 hlen3
  generalize hw4 : (w.take idx4).count false = z4 at hcnt4 hlen4
  have hr0 := isTauPrefixPair_residue hp0
  have hr1 := isTauPrefixPair_residue hp1
  have hr2 := isTauPrefixPair_residue hp2
  have hr3 := isTauPrefixPair_residue hp3
  have hr4 := isTauPrefixPair_residue hp4
  have hrem_eq := ap5_five_div_and_eq_rem
    (3 * (C00 : Int) - (start : Int))
    (3 * (d0 : Int) - (m : Int))
    (z0 : Int) (z1 : Int) (z2 : Int) (z3 : Int) (z4 : Int)
    (3 * (c0p0 : Int) - (lenp0 : Int))
    (3 * (c0p1 : Int) - (lenp1 : Int))
    (3 * (c0p2 : Int) - (lenp2 : Int))
    (3 * (c0p3 : Int) - (lenp3 : Int))
    (3 * (c0p4 : Int) - (lenp4 : Int))
    (by omega) (by omega) (by omega) (by omega) (by omega)
    hr0 hr1 hr2 hr3 hr4
  have hp10 := isTauPrefixPair_inj hp1 hp0 hrem_eq.1
  have hp20 := isTauPrefixPair_inj hp2 hp0 hrem_eq.2.1
  have hp30 := isTauPrefixPair_inj hp3 hp0 hrem_eq.2.2.1
  have hp40 := isTauPrefixPair_inj hp4 hp0 hrem_eq.2.2.2
  rcases hp10 with ⟨rfl, rfl⟩
  rcases hp20 with ⟨rfl, rfl⟩
  rcases hp30 with ⟨rfl, rfl⟩
  rcases hp40 with ⟨rfl, rfl⟩
  have hd0_le_m : d0 ≤ m := by
    have hlen_sub : (((tau w).drop start).take m).length ≤ m := List.length_take_le _ _
    exact Nat.le_trans List.count_le_length hlen_sub
  -- Pairwise step solve (tiny 6-variable linear systems)
  have hstep01 : idx0 < idx1 ∧ 5 * (idx1 - idx0) = 2 * m - d0 ∧
      5 * ((z1 : Int) - (z0 : Int)) = 3 * (d0 : Int) - (m : Int) := by
    clear hp0 hp1 hp2 hp3 hp4 hr0 hr1 hr2 hr3 hr4 hrem_eq hCut hC0_step hall
    omega
  have hstep12 : idx1 < idx2 ∧ 5 * (idx2 - idx1) = 2 * m - d0 ∧
      5 * ((z2 : Int) - (z1 : Int)) = 3 * (d0 : Int) - (m : Int) := by
    clear hp0 hp1 hp2 hp3 hp4 hr0 hr1 hr2 hr3 hr4 hrem_eq hCut hC0_step hall
    omega
  have hstep23 : idx2 < idx3 ∧ 5 * (idx3 - idx2) = 2 * m - d0 ∧
      5 * ((z3 : Int) - (z2 : Int)) = 3 * (d0 : Int) - (m : Int) := by
    clear hp0 hp1 hp2 hp3 hp4 hr0 hr1 hr2 hr3 hr4 hrem_eq hCut hC0_step hall
    omega
  have hstep34 : idx3 < idx4 ∧ 5 * (idx4 - idx3) = 2 * m - d0 ∧
      5 * ((z4 : Int) - (z3 : Int)) = 3 * (d0 : Int) - (m : Int) := by
    clear hp0 hp1 hp2 hp3 hp4 hr0 hr1 hr2 hr3 hr4 hrem_eq hCut hC0_step hall
    omega
  let mw : Nat := idx1 - idx0
  have hidx_rel : 1 ≤ mw ∧
      idx1 = idx0 + 1 * mw ∧ idx2 = idx0 + 2 * mw ∧
      idx3 = idx0 + 3 * mw ∧ idx4 = idx0 + 4 * mw ∧
      (z1 : Int) - (z0 : Int) = (z2 : Int) - (z1 : Int) ∧
      (z2 : Int) - (z1 : Int) = (z3 : Int) - (z2 : Int) ∧
      (z3 : Int) - (z2 : Int) = (z4 : Int) - (z3 : Int) := by
    clear hp0 hp1 hp2 hp3 hp4 hr0 hr1 hr2 hr3 hr4 hrem_eq hCut hC0_step hall
      hcnt0 hcnt1 hcnt2 hcnt3 hcnt4 hlen0 hlen1 hlen2 hlen3 hlen4 hst0 hst1 hst2 hst3
    dsimp [mw]
    omega
  refine ⟨mw, idx0, hidx_rel.1, by omega, fun j hj => ?_⟩
  have hsub_cnt : ∀ a b : Nat, a ≤ b → b ≤ w.length →
      ((w.drop a).take (b - a)).count false + (w.take a).count false = (w.take b).count false := by
    intro a b hab hbw
    have hsplit : w.take b = w.take a ++ (w.drop a).take (b - a) := by
      conv_lhs => rw [← List.take_append_drop a w, List.take_append]
      have hta : (w.take a).length = a := by simp; omega
      rw [hta, List.take_of_length_le (by rw [hta]; exact hab)]
    rw [hsplit, List.count_append]
    omega
  have hs0 := hsub_cnt idx0 idx1 (by omega) hidx1
  have hs1 := hsub_cnt idx1 idx2 (by omega) hidx2
  have hs2 := hsub_cnt idx2 idx3 (by omega) hidx3
  have hs3 := hsub_cnt idx3 idx4 (by omega) hidx4
  rw [hw0, hw1] at hs0
  rw [hw1, hw2] at hs1
  rw [hw2, hw3] at hs2
  rw [hw3, hw4] at hs3
  have hd01 : idx1 - idx0 = mw := by omega
  have hd12 : idx2 - idx1 = mw := by omega
  have hd23 : idx3 - idx2 = mw := by omega
  have hd34 : idx4 - idx3 = mw := by omega
  rw [hd01] at hs0
  rw [hd12] at hs1
  rw [hd23] at hs2
  rw [hd34] at hs3
  match j, hj with
  | 0, _ => simp
  | 1, _ => rw [← hidx_rel.2.1]; omega
  | 2, _ => rw [← hidx_rel.2.2.1]; omega
  | 3, _ => rw [← hidx_rel.2.2.2.1]; omega

theorem tauIter_abelianFourFree :
    ∀ t : Nat, ¬ HasAbelianPowerSubword 4 (tauIter t [false])
  | 0 => by
      rintro ⟨m, start, hm, hbound, _⟩
      simp [tauIter] at hbound
      omega
  | t + 1 => by
      intro hpow
      exact tauIter_abelianFourFree t (tau_abelianFourFree (tauIter t [false]) hpow)

theorem revComp_abelianFourFree {w : List Bool} (hfree : ¬ HasAbelianPowerSubword 4 w) :
    ¬ HasAbelianPowerSubword 4 (revComp w) := by
  rintro ⟨m, start, hm, hbound, hall⟩
  apply hfree
  have hbound_w : start + 4 * m ≤ w.length := by simpa using hbound
  let st' := w.length - (start + 4 * m)
  refine ⟨m, st', hm, by dsimp [st']; omega, fun j hj => ?_⟩
  have hr : 3 - j < 4 := by omega
  have hblock : ∀ t : Nat, t < 4 →
      ((w.drop (st' + t * m)).take m).count false =
        m - (((revComp w).drop (start + (3 - t) * m)).take m).count false := by
    intro t ht
    have htm_sum : t * m + m + (3 - t) * m = 4 * m := by
      have h3t : t + 1 + (3 - t) = 4 := by omega
      calc
        t * m + m + (3 - t) * m = (t + 1 + (3 - t)) * m := by
          simp [Nat.add_mul, Nat.add_assoc]
        _ = 4 * m := by rw [h3t]
    have hst_bound : (st' + t * m) + m ≤ w.length := by
      dsimp [st']; omega
    have hsub : (((revComp w).drop (start + (3 - t) * m)).take m) =
        revComp ((w.drop (st' + t * m)).take m) := by
      unfold revComp
      rw [← List.map_drop, ← List.map_take]
      congr 1
      rw [reverse_drop_take w (st' + t * m) m hst_bound]
      congr 2
      dsimp [st']; omega
    rw [hsub, count_false_revComp]
    have hle : ((w.drop (st' + t * m)).take m).count false ≤
        ((w.drop (st' + t * m)).take m).length := List.count_le_length
    have hlen : ((w.drop (st' + t * m)).take m).length = m := by
      simp; omega
    rw [hlen] at hle ⊢
    omega
  have hb_j := hblock j hj
  have hb_0 := hblock 0 (by decide)
  simp only [Nat.zero_mul, Nat.add_zero, Nat.sub_zero] at hb_0
  rw [hb_j, hb_0, hall (3 - j) hr, hall 3 (by decide)]

/-! ## Two-Block `τ^5` Factor Coverage (`|u| ≤ 451`) -/

theorem flatMap_isSubword_two_blocks (f : Bool → List Bool) (L : Nat)
    (hL : ∀ b : Bool, L ≤ (f b).length) :
    ∀ (v u : List Bool),
      IsSubword u (v.flatMap f) →
      u.length ≤ L + 1 →
      ∃ a b : Bool, IsSubword u (f a ++ f b)
  | [], u, ⟨i, hlen, _⟩, _ => by
      simp only [List.flatMap_nil, List.length_nil] at hlen
      have hu0 : u.length = 0 := by omega
      have hu : u = [] := List.length_eq_zero_iff.mp hu0
      subst hu
      exact ⟨false, false, 0, by simp, by simp⟩
  | [a], u, hsub, _ =>
      ⟨a, false, isSubword_append_left (f false) (by simpa using hsub)⟩
  | a :: b :: rest, u, ⟨i, hlen, htake⟩, hulen => by
      simp only [List.flatMap_cons] at hlen htake
      by_cases hi : i < (f a).length
      · refine ⟨a, b, i, ?_, ?_⟩
        · rw [List.length_append]
          have hfb := hL b
          omega
        · have hpre : i + u.length ≤ (f a ++ f b).length := by
            rw [List.length_append]
            have hfb := hL b
            omega
          have hassoc : f a ++ (f b ++ rest.flatMap f) = (f a ++ f b) ++ rest.flatMap f := by
            rw [List.append_assoc]
          rw [hassoc] at htake
          have hdrop1 : (((f a ++ f b) ++ rest.flatMap f).drop i) =
              ((f a ++ f b).drop i) ++ rest.flatMap f :=
            List.drop_append_of_le_length (by rw [List.length_append]; omega)
          rw [hdrop1] at htake
          have htake1 : (((f a ++ f b).drop i ++ rest.flatMap f).take u.length) =
              ((f a ++ f b).drop i).take u.length :=
            List.take_append_of_le_length (by rw [List.length_drop]; omega)
          rw [htake1] at htake
          exact htake
      · have hge : (f a).length ≤ i := Nat.le_of_not_lt hi
        have hsub' : IsSubword u ((b :: rest).flatMap f) := by
          refine ⟨i - (f a).length, ?_, ?_⟩
          · simp only [List.flatMap_cons]
            rw [List.length_append] at hlen
            omega
          · simp only [List.flatMap_cons]
            have hdrop_ge : (f a ++ (f b ++ rest.flatMap f)).drop i =
                (f b ++ rest.flatMap f).drop (i - (f a).length) := by
              rw [List.drop_append, List.drop_eq_nil_of_le hge, List.nil_append]
            rw [hdrop_ge] at htake
            exact htake
        exact flatMap_isSubword_two_blocks f L hL (b :: rest) u hsub' hulen

/-- Fifth iterate `τ^5([b])` on a single bit `b`. -/
def tau5Single (b : Bool) : List Bool :=
  tauIter 5 [b]

/-- The four `τ^5` two-letter blocks covering all factors of `τ^t(0)` (`t ≥ 5`) of length `≤ 451`. -/
def tau5Pair (a b : Bool) : List Bool :=
  tau5Single a ++ tau5Single b

set_option maxRecDepth 20000 in
theorem length_tau5Single_false : (tau5Single false).length = 725 := by decide

set_option maxRecDepth 20000 in
theorem length_tau5Single_true  : (tau5Single true).length  = 450 := by decide

theorem tau5Single_ge_450 (b : Bool) : 450 ≤ (tau5Single b).length := by
  cases b
  · rw [length_tau5Single_false]; decide
  · rw [length_tau5Single_true]

/-- **Two-Block Coverage Theorem**:
For every `t ≥ 5`, every contiguous subword `u` of `tauIter t [false]` of length `|u| ≤ 451` is a
contiguous subword of `tau5Pair a b` for some `a, b ∈ {false, true}`. -/
theorem subword_of_tau5Pair {t : Nat} (ht : 5 ≤ t) {u : List Bool}
    (hsub : IsSubword u (tauIter t [false])) (hlen : u.length ≤ 451) :
    ∃ a b : Bool, IsSubword u (tau5Pair a b) := by
  have heq : t = 5 + (t - 5) := by omega
  rw [heq, tauIter_add, tauIter_flatMap 5 (tauIter (t - 5) [false])] at hsub
  exact flatMap_isSubword_two_blocks tau5Single 450 tau5Single_ge_450
    (tauIter (t - 5) [false]) u hsub hlen

/-! ## Balanced Segment Tree and Binary Range Quantifier for Pure-Kernel `decide` -/

/-- Binary range universal quantifier with structural `fuel` (logarithmic recursion depth). -/
def allRangeBin : Nat → Nat → Nat → (Nat → Bool) → Bool
  | 0, lo, hi, p => (List.range (hi - lo)).all (fun d => p (lo + d))
  | fuel + 1, lo, hi, p =>
      if hi ≤ lo then true
      else if lo + 1 == hi then p lo
      else
        let mid := (lo + hi) / 2
        allRangeBin fuel lo mid p && allRangeBin fuel mid hi p

theorem allRangeBin_iff :
    ∀ (fuel lo hi : Nat) (p : Nat → Bool),
      allRangeBin fuel lo hi p = true ↔ ∀ i : Nat, lo ≤ i → i < hi → p i = true
  | 0, lo, hi, p => by
      simp only [allRangeBin, List.all_eq_true, List.mem_range]
      constructor
      · intro h i hlo hhi
        have h1 := h (i - lo) (by omega)
        have heq : lo + (i - lo) = i := by omega
        rwa [heq] at h1
      · intro h d hd
        exact h (lo + d) (by omega) (by omega)
  | fuel + 1, lo, hi, p => by
      simp only [allRangeBin]
      by_cases hle : hi ≤ lo
      · simp only [hle, ↓reduceIte, true_iff]
        intro i hlo hhi; omega
      · simp only [hle, ↓reduceIte]
        by_cases h1 : (lo + 1 == hi) = true
        · simp only [h1, ↓reduceIte]
          have hhi_eq : hi = lo + 1 := (beq_iff_eq.mp h1).symm
          constructor
          · intro hp i hlo hhi
            have hieq : i = lo := by omega
            subst hieq; exact hp
          · intro hall
            exact hall lo (Nat.le_refl lo) (by omega)
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
          have hne : lo + 1 ≠ hi := fun he => h1 (beq_iff_eq.mpr he)
          set mid := (lo + hi) / 2
          rw [allRangeBin_iff fuel lo mid p, allRangeBin_iff fuel mid hi p]
          constructor
          · rintro ⟨hL, hR⟩ i hlo hhi
            by_cases him : i < mid
            · exact hL i hlo him
            · exact hR i (by omega) hhi
          · intro hall
            exact ⟨fun i hlo him => hall i hlo (by dsimp [mid] at him; omega),
                   fun i hmi hhi => hall i (by dsimp [mid] at hmi; omega) hhi⟩

/-- Balanced segment tree over a list for `O(log n)` random access in Lean's pure kernel. -/
inductive SegTree (α : Type) where
  | leaf (vals : List α)
  | branch (mid : Nat) (left right : SegTree α)

def SegTree.build {α : Type} : Nat → Nat → List α → SegTree α
  | 0, _, xs => .leaf xs
  | fuel + 1, base, xs =>
      let len := xs.length
      if len ≤ 8 then .leaf xs
      else
        let half := len / 2
        .branch (base + half)
          (SegTree.build fuel base (xs.take half))
          (SegTree.build fuel (base + half) (xs.drop half))

def SegTree.get {α : Type} (t : SegTree α) (default : α) (base idx : Nat) : α :=
  match t with
  | .leaf vals => vals.getD (idx - base) default
  | .branch mid left right =>
      if idx < mid then left.get default base idx
      else right.get default mid idx

theorem getD_take_lt {α : Type} (xs : List α) (half k : Nat) (d : α) (hk : k < half) :
    (xs.take half).getD k d = xs.getD k d := by
  by_cases hkx : k < xs.length
  · have hkt : k < (xs.take half).length := by simp; omega
    simp [List.getD, List.getElem?_eq_getElem hkx, List.getElem?_eq_getElem hkt]
  · have h1 : (xs.take half)[k]? = none := List.getElem?_eq_none (by simp; omega)
    have h2 : xs[k]? = none := List.getElem?_eq_none (by omega)
    simp [List.getD, h1, h2]

theorem getD_drop_add {α : Type} (xs : List α) (half k : Nat) (d : α) (hhalf : half ≤ xs.length) :
    (xs.drop half).getD k d = xs.getD (half + k) d := by
  by_cases hkx : half + k < xs.length
  · have hkd : k < (xs.drop half).length := by simp; omega
    simp [List.getD, List.getElem?_eq_getElem hkx, List.getElem?_eq_getElem hkd]
  · have h1 : (xs.drop half)[k]? = none := List.getElem?_eq_none (by simp; omega)
    have h2 : xs[half + k]? = none := List.getElem?_eq_none (by omega)
    simp [List.getD, h1, h2]

theorem SegTree.get_build {α : Type} (d : α) :
    ∀ (fuel base : Nat) (xs : List α) (idx : Nat),
      base ≤ idx →
      (SegTree.build fuel base xs).get d base idx = xs.getD (idx - base) d
  | 0, _, _, _, _ => rfl
  | fuel + 1, base, xs, idx, hbase => by
      simp only [SegTree.build]
      by_cases hle : xs.length ≤ 8
      · simp [hle, SegTree.get]
      · simp only [hle, ↓reduceIte, SegTree.get]
        set half := xs.length / 2
        by_cases hlt : idx < base + half
        · simp only [hlt, ↓reduceIte]
          rw [SegTree.get_build d fuel base (xs.take half) idx hbase]
          exact getD_take_lt xs half (idx - base) d (by omega)
        · simp only [hlt, ↓reduceIte]
          have hge : base + half ≤ idx := Nat.le_of_not_lt hlt
          rw [SegTree.get_build d fuel (base + half) (xs.drop half) idx hge]
          rw [getD_drop_add xs half (idx - (base + half)) d (by dsimp [half]; omega)]
          congr 1; omega

/-- Prefix zero-count list `[cur, c₁, c₂, ...]` of length `xs.length + 1`. -/
def prefZeroAcc (cur : Nat) : List Bool → List Nat
  | [] => [cur]
  | b :: bs => cur :: prefZeroAcc (if b then cur else cur + 1) bs

theorem prefZeroAcc_length :
    ∀ (xs : List Bool) (cur : Nat), (prefZeroAcc cur xs).length = xs.length + 1
  | [], _ => rfl
  | _ :: bs, cur => by simp [prefZeroAcc, prefZeroAcc_length bs]

theorem prefZeroAcc_getD :
    ∀ (xs : List Bool) (cur i : Nat),
      i ≤ xs.length →
      (prefZeroAcc cur xs).getD i 0 = cur + (xs.take i).count false
  | [], _, 0, _ => rfl
  | _ :: _, _, 0, _ => rfl
  | [], _, _ + 1, hi => by simp at hi
  | b :: bs, cur, i + 1, hi => by
      have hi' : i ≤ bs.length := by simp at hi; omega
      have hget : (prefZeroAcc cur (b :: bs)).getD (i + 1) 0 =
          (prefZeroAcc (if b then cur else cur + 1) bs).getD i 0 := rfl
      rw [hget, prefZeroAcc_getD bs _ i hi', List.take_succ_cons, count_false_cons]
      cases b
      · simp; omega
      · simp

theorem subword_count_false_from_pref (xs : List Bool) (i len : Nat) (h : i + len ≤ xs.length) :
    ((xs.drop i).take len).count false =
      (prefZeroAcc 0 xs).getD (i + len) 0 - (prefZeroAcc 0 xs).getD i 0 := by
  rw [prefZeroAcc_getD xs 0 (i + len) h, prefZeroAcc_getD xs 0 i (by omega)]
  simp only [Nat.zero_add]
  have hsplit : xs.take (i + len) = xs.take i ++ (xs.drop i).take len := by
    conv_lhs => rw [← List.take_append_drop i xs, List.take_append]
    have hti : (xs.take i).length = i := by simp; omega
    rw [hti, List.take_of_length_le (by rw [hti]; omega)]
    congr 2; omega
  rw [hsplit, List.count_append]
  omega

/-! ## Certified Discrepancy Bounds on `τ^4` Cover Word and All `τ^t(0)` Factors (`t ≥ 4`) -/

/-- Fourth iterate `τ^4([b])` on a single bit `b` (`|τ^4(0)| = 200`, `|τ^4(1)| = 125`). -/
def tau4Single (b : Bool) : List Bool :=
  tauIter 4 [b]

/-- Single 850-bit cover word `τ^4(0) ++ τ^4(0) ++ τ^4(1) ++ τ^4(1) ++ τ^4(0)` containing all four
two-block words `τ^4(a) ++ τ^4(b)` as contiguous subwords. -/
def tau4CoverWord : List Bool :=
  tau4Single false ++ tau4Single false ++ tau4Single true ++ tau4Single true ++ tau4Single false

set_option maxRecDepth 20000 in
theorem length_tau4Single_false : (tau4Single false).length = 200 := by decide

set_option maxRecDepth 20000 in
theorem length_tau4Single_true  : (tau4Single true).length  = 125 := by decide

theorem tau4Single_ge_125 (b : Bool) : 125 ≤ (tau4Single b).length := by
  cases b
  · rw [length_tau4Single_false]; decide
  · rw [length_tau4Single_true]

theorem tau4Pair_subword_cover (a b : Bool) :
    IsSubword (tau4Single a ++ tau4Single b) tau4CoverWord := by
  unfold tau4CoverWord
  cases a <;> cases b
  · -- 00: prefix of (((0 ++ 0) ++ 1) ++ 1) ++ 0
    exact isSubword_append_left _ (isSubword_append_left _ (isSubword_append_left _ (isSubword_refl _)))
  · -- 01: middle of ((0 ++ (0 ++ 1)) ++ 1) ++ 0
    have h1 : IsSubword (tau4Single false ++ tau4Single true)
        (tau4Single false ++ tau4Single false ++ tau4Single true) := by
      rw [List.append_assoc]
      exact isSubword_append_right _ (isSubword_refl _)
    exact isSubword_append_left _ (isSubword_append_left _ h1)
  · -- 10: suffix of (((0 ++ 0) ++ 1) ++ (1 ++ 0))
    have h1 : tau4Single false ++ tau4Single false ++ tau4Single true ++ tau4Single true ++ tau4Single false =
        (tau4Single false ++ tau4Single false ++ tau4Single true) ++ (tau4Single true ++ tau4Single false) := by
      simp [List.append_assoc]
    rw [h1]
    exact isSubword_append_right _ (isSubword_refl _)
  · -- 11: middle of (((0 ++ 0) ++ (1 ++ 1)) ++ 0)
    have h1 : IsSubword (tau4Single true ++ tau4Single true)
        (tau4Single false ++ tau4Single false ++ tau4Single true ++ tau4Single true) := by
      have ha : tau4Single false ++ tau4Single false ++ tau4Single true ++ tau4Single true =
          (tau4Single false ++ tau4Single false) ++ (tau4Single true ++ tau4Single true) := by
        simp [List.append_assoc]
      rw [ha]
      exact isSubword_append_right _ (isSubword_refl _)
    exact isSubword_append_left _ h1

theorem subword_of_tau4CoverWord {t : Nat} (ht : 4 ≤ t) {u : List Bool}
    (hsub : IsSubword u (tauIter t [false])) (hlen : u.length ≤ 126) :
    IsSubword u tau4CoverWord := by
  have heq : t = 4 + (t - 4) := by omega
  rw [heq, tauIter_add, tauIter_flatMap 4 (tauIter (t - 4) [false])] at hsub
  rcases flatMap_isSubword_two_blocks tau4Single 125 tau4Single_ge_125
    (tauIter (t - 4) [false]) u hsub hlen with ⟨a, b, hab⟩
  exact IsSubword.trans hab (tau4Pair_subword_cover a b)

/-- Pure-`Nat` linear sliding-window check that every length-`len` window (`len ∈ [lenLo, lenHi)`)
of `tau4CoverWord` satisfies `len + minDPlus3 ≤ 2 * c0 + 3` and `2 * c0 ≤ len + maxD`. -/
def checkNatDeltaCover (lenLo lenHi minDPlus3 maxD : Nat) : Bool :=
  let w := tau4CoverWord
  allRangeBin 6 lenLo lenHi fun len =>
    (winCounts len w).all fun c0 =>
      Nat.ble (len + minDPlus3) (2 * c0 + 3) && Nat.ble (2 * c0) (len + maxD)

theorem checkNatDeltaCover_sound (lenLo lenHi minDPlus3 maxD : Nat)
    (hchk : checkNatDeltaCover lenLo lenHi minDPlus3 maxD = true)
    {t : Nat} (ht : 4 ≤ t) {u : List Bool}
    (hsub : IsSubword u (tauIter t [false]))
    (h126 : u.length ≤ 126)
    (hlo : lenLo ≤ u.length) (hhi : u.length < lenHi) :
    (minDPlus3 : Int) - 3 ≤ delta u ∧ delta u ≤ (maxD : Int) := by
  unfold checkNatDeltaCover at hchk
  dsimp only at hchk
  have hcov : IsSubword u tau4CoverWord := subword_of_tau4CoverWord ht hsub h126
  rcases hcov with ⟨i, hilen, htake⟩
  have hlen_ok : u.length ≤ tau4CoverWord.length := by omega
  have h1 := (allRangeBin_iff 6 lenLo lenHi _).mp hchk u.length hlo hhi
  rw [winCounts_eq_map u.length tau4CoverWord hlen_ok, List.all_eq_true] at h1
  have hmem : ((tau4CoverWord.drop i).take u.length).count false ∈
      (List.range (tau4CoverWord.length + 1 - u.length)).map
        (fun idx => ((tau4CoverWord.drop idx).take u.length).count false) := by
    rw [List.mem_map]
    exact ⟨i, List.mem_range.mpr (by omega), rfl⟩
  have h2 := h1 _ hmem
  rw [htake] at h2
  simp only [Bool.and_eq_true, Nat.ble_eq] at h2
  unfold delta
  omega

set_option maxRecDepth 20000 in
theorem cert_delta_1_to_28 :
    checkNatDeltaCover 1 29 0 12 = true := by
  decide

set_option maxRecDepth 20000 in
theorem cert_delta_29_to_57 :
    checkNatDeltaCover 29 58 4 100 = true := by
  decide

set_option maxRecDepth 20000 in
theorem cert_delta_64_to_92 :
    checkNatDeltaCover 64 93 9 100 = true := by
  decide

set_option maxRecDepth 20000 in
theorem cert_delta_78_to_106 :
    checkNatDeltaCover 78 107 11 100 = true := by
  decide

set_option maxRecDepth 20000 in
theorem cert_delta_86_to_114 :
    checkNatDeltaCover 86 115 13 100 = true := by
  decide

/-- Every factor `u` of `tauIter t [false]` (`t ≥ 5`) with `|u| ≥ 29` satisfies `Δ(u) ≥ 1`. -/
theorem tauIter_factor_delta_ge_one {t : Nat} (ht : 5 ≤ t) :
    ∀ {u : List Bool}, IsSubword u (tauIter t [false]) → 29 ≤ u.length → 1 ≤ delta u := by
  have ht4 : 4 ≤ t := by omega
  intro u hsub hge
  suffices ∀ n : Nat, ∀ u : List Bool, u.length = n →
      IsSubword u (tauIter t [false]) → 29 ≤ n → 1 ≤ delta u by
    exact this u.length u rfl hsub hge
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro u hlen hsub h29
      by_cases h57 : n < 58
      · have hb := (checkNatDeltaCover_sound 29 58 4 100 cert_delta_29_to_57 ht4 hsub
          (by omega) (by omega) (by omega)).1
        omega
      · have hu29 : 29 ≤ u.length := by omega
        have hsplit : u = u.take 29 ++ u.drop 29 := (List.take_append_drop 29 u).symm
        have hsub1 : IsSubword (u.take 29) (tauIter t [false]) :=
          isSubword_take 29 hu29 hsub
        have hsub2 : IsSubword (u.drop 29) (tauIter t [false]) :=
          isSubword_drop 29 hu29 hsub
        have htlen : (u.take 29).length = 29 := List.length_take_of_le hu29
        have hd1 : (4 : Int) - 3 ≤ delta (u.take 29) :=
          (checkNatDeltaCover_sound 29 58 4 100 cert_delta_29_to_57 ht4 hsub1
            (by omega) (by omega) (by omega)).1
        have hd2 : 1 ≤ delta (u.drop 29) :=
          ih (n - 29) (by omega) (u.drop 29) (by simp [hlen]) hsub2 (by omega)
        rw [hsplit, delta_append]
        omega

/-- Every factor `u` of `tauIter t [false]` (`t ≥ 5`) of any length satisfies `Δ(u) ≥ -3`. -/
theorem tauIter_factor_delta_ge_neg_three {t : Nat} (ht : 5 ≤ t) {u : List Bool}
    (hsub : IsSubword u (tauIter t [false])) :
    (-3 : Int) ≤ delta u := by
  have ht4 : 4 ≤ t := by omega
  by_cases h0 : u.length = 0
  · have hu : u = [] := List.length_eq_zero_iff.mp h0
    subst hu; decide
  · by_cases h29 : u.length < 29
    · have hb := (checkNatDeltaCover_sound 1 29 0 12 cert_delta_1_to_28 ht4 hsub
        (by omega) (by omega) h29).1
      omega
    · have h1 := tauIter_factor_delta_ge_one ht hsub (by omega)
      omega

/-- Every factor `u` of `tauIter t [false]` (`t ≥ 5`) with `|u| ≤ 28` satisfies `|Δ(u)| ≤ 12`. -/
theorem tauIter_factor_abs_delta_le_twelve {t : Nat} (ht : 5 ≤ t) {u : List Bool}
    (hsub : IsSubword u (tauIter t [false])) (hle : u.length ≤ 28) :
    (-12 : Int) ≤ delta u ∧ delta u ≤ 12 := by
  have ht4 : 4 ≤ t := by omega
  by_cases h0 : u.length = 0
  · have hu : u = [] := List.length_eq_zero_iff.mp h0
    subst hu; decide
  · have hb := checkNatDeltaCover_sound 1 29 0 12 cert_delta_1_to_28 ht4 hsub
      (by omega) (by omega) (by omega)
    omega

private theorem extend_delta_threshold {t : Nat} (ht : 5 ≤ t) (L₀ : Nat) (D₀ : Int)
    (hbase : ∀ v : List Bool, IsSubword v (tauIter t [false]) →
      L₀ ≤ v.length → v.length < L₀ + 29 → D₀ ≤ delta v) :
    ∀ u : List Bool, IsSubword u (tauIter t [false]) → L₀ ≤ u.length → D₀ ≤ delta u := by
  suffices ∀ n : Nat, ∀ u : List Bool, u.length = n →
      IsSubword u (tauIter t [false]) → L₀ ≤ n → D₀ ≤ delta u by
    intro u hsub hge
    exact this u.length u rfl hsub hge
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro u hlen hsub hge
      by_cases hwin : n < L₀ + 29
      · exact hbase u hsub (by omega) (by omega)
      · have h29 : 29 ≤ u.length := by omega
        have hsplit : u = u.take 29 ++ u.drop 29 := (List.take_append_drop 29 u).symm
        have hsub1 : IsSubword (u.take 29) (tauIter t [false]) :=
          isSubword_take 29 h29 hsub
        have hsub2 : IsSubword (u.drop 29) (tauIter t [false]) :=
          isSubword_drop 29 h29 hsub
        have htlen : (u.take 29).length = 29 := List.length_take_of_le h29
        have hd1 : 1 ≤ delta (u.take 29) :=
          tauIter_factor_delta_ge_one ht hsub1 (by omega)
        have hd2 : D₀ ≤ delta (u.drop 29) :=
          ih (n - 29) (by omega) (u.drop 29) (by simp [hlen]) hsub2 (by omega)
        rw [hsplit, delta_append]
        omega

theorem tauIter_factor_delta_ge_six {t : Nat} (ht : 5 ≤ t) {u : List Bool}
    (hsub : IsSubword u (tauIter t [false])) (hge : 64 ≤ u.length) :
    (6 : Int) ≤ delta u :=
  extend_delta_threshold ht 64 6
    (fun _ hv h1 h2 => by
      have hb := (checkNatDeltaCover_sound 64 93 9 100 cert_delta_64_to_92 (by omega) hv
        (by omega) h1 h2).1
      omega)
    u hsub hge

theorem tauIter_factor_delta_ge_eight {t : Nat} (ht : 5 ≤ t) {u : List Bool}
    (hsub : IsSubword u (tauIter t [false])) (hge : 78 ≤ u.length) :
    (8 : Int) ≤ delta u :=
  extend_delta_threshold ht 78 8
    (fun _ hv h1 h2 => by
      have hb := (checkNatDeltaCover_sound 78 107 11 100 cert_delta_78_to_106 (by omega) hv
        (by omega) h1 h2).1
      omega)
    u hsub hge

theorem tauIter_factor_delta_ge_ten {t : Nat} (ht : 5 ≤ t) {u : List Bool}
    (hsub : IsSubword u (tauIter t [false])) (hge : 86 ≤ u.length) :
    (10 : Int) ≤ delta u :=
  extend_delta_threshold ht 86 10
    (fun _ hv h1 h2 => by
      have hb := (checkNatDeltaCover_sound 86 115 13 100 cert_delta_86_to_114 (by omega) hv
        (by omega) h1 h2).1
      omega)
    u hsub hge

end TruthMines.Results.CyclicAbelianPowers
