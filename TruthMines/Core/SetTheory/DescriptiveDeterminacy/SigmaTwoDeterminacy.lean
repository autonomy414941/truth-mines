/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Topology.GDelta.Basic
public import TruthMines.Core.SetTheory.DescriptiveDeterminacy.InfiniteGames
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Pairing

/-!
# Wolfe's Determinacy Theorem for $\Sigma^0_2$ ($F_\sigma$) and $\Pi^0_2$ ($G_\delta$) Games

This module proves **Wolfe's Determinacy Theorem** (Wolfe 1955) for infinite two-player games on `ℕ → α` with an arbitrary
discrete move type `α`:

- `wolfe_sigmaTwo_determinacy`: every $F_\sigma$ ($\Sigma^0_2$) payoff set `⋃ n : ℕ, F n`
  (with each `IsClosed (F n)`) is determined.
- `wolfe_piTwo_determinacy`, `wolfe_isGδ_determinacy`: every $G_\delta$ ($\Pi^0_2$) payoff set
  `⋂ n : ℕ, U n` (with each `IsOpen (U n)`), equivalently every `IsGδ` set, is determined.
- `isOpen_eq_iUnion_isClopen`: in `ℕ → α` with discrete `α` (not necessarily countable), every open
  set is a countable union of clopen sets.
- `isDetermined_diff_of_isClosed`, `isDetermined_inter_of_isClosed_isOpen`,
  `isDetermined_union_of_isClosed_isOpen`, `isDetermined_isLocallyClosed`,
  `isDetermined_iUnion_isLocallyClosed`: determinacy of differences of closed sets ($D_2(\Pi^0_1)$),
  locally closed sets, and countable unions thereof (covering all finite Boolean combinations of
  open and closed sets).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.SetTheory.DescriptiveDeterminacy

section WolfeHelpers

variable {α : Type*}

/-- The set of finite positions `p` that have no infinite extension inside `C`. -/
def Avoids (C : Set (ℕ → α)) : Set (List α) :=
  { p | ∀ y : ℕ → α, Stream'.take p.length y = p → y ∉ C }

theorem not_mem_of_streamTake_mem_avoids {C : Set (ℕ → α)} {x : ℕ → α} {k : ℕ}
    (h : Stream'.take k x ∈ Avoids C) : x ∉ C :=
  h x (by simp [streamTake_length])

theorem mem_of_forall_not_mem_avoids [TopologicalSpace α] [DiscreteTopology α]
    {C : Set (ℕ → α)} (hC : IsClosed C) {x : ℕ → α} (m : ℕ)
    (h : ∀ k : ℕ, m ≤ k → Stream'.take k x ∉ Avoids C) : x ∈ C := by
  by_contra hx
  obtain ⟨N, hN⟩ := isOpen_pi_discrete_iff.mp hC.isOpen_compl x hx
  have hav : Stream'.take (max m N) x ∈ Avoids C := by
    intro y hy
    have hyN : Stream'.take N y = Stream'.take N x := by
      have htake := congrArg (List.take N) hy
      have hle : N ≤ max m N := le_max_right m N
      simp only [streamTake_length, streamTake_take, Nat.min_eq_right hle] at htake
      exact htake
    exact hN y hyN
  exact h (max m N) (le_max_left m N) hav

/-- **Wolfe's Open-Escape Forcing Lemma**: if `F : ℕ → Set (ℕ → α)` is a sequence of closed sets,
`A = ⋃ n, F n`, and `p` is a position from which Player I has no winning strategy for `A`, then
for every `n : ℕ` Player II has a strategy from `p` forcing the play to reach a strictly longer
position that both remains outside Player I's winning region and avoids `F n`. -/
theorem wolfe_avoid_step [TopologicalSpace α] [DiscreteTopology α]
    {F : ℕ → Set (ℕ → α)} (hF : ∀ n : ℕ, IsClosed (F n)) (n : ℕ) {p : List α}
    (hp : ¬ HasWinningStrategyIFrom p (⋃ m : ℕ, F m)) :
    ∃ τ : StrategyII α, ∀ x : ℕ → α, ConsistentIIFrom p τ x →
      ∃ k : ℕ, p.length < k ∧
        ¬ HasWinningStrategyIFrom (Stream'.take k x) (⋃ m : ℕ, F m) ∧
        Stream'.take k x ∈ Avoids (F n) := by
  classical
  let A : Set (ℕ → α) := ⋃ m : ℕ, F m
  let L : Set (List α) := { q | ¬ HasWinningStrategyIFrom q A }
  let T : Set (List α) := { q | p.length < q.length ∧ q ∈ L ∧ q ∈ Avoids (F n) }
  let B : Set (ℕ → α) := ({ x : ℕ → α | ∃ k : ℕ, Stream'.take k x ∈ T })ᶜ
  have hB : IsClosed B := isClosed_compl_reach T
  rcases gale_stewart_from_closed p hB with hI | hII
  · exfalso
    apply hp
    obtain ⟨σp, hσp⟩ := hI
    let winI : ∀ q : List α, HasWinningStrategyIFrom q A → StrategyI α :=
      fun _ hq => Classical.choose hq
    have hwinI : ∀ q (hq : HasWinningStrategyIFrom q A),
        IsWinningStrategyIFrom q A (winI q hq) :=
      fun _ hq => Classical.choose_spec hq
    let σ : StrategyI α := fun s =>
      if hex : ∃ k : ℕ, p.length ≤ k ∧ k ≤ s.1.length ∧ HasWinningStrategyIFrom (s.1.take k) A then
        let k₀ := Nat.find hex
        have hk₀ : p.length ≤ k₀ ∧ k₀ ≤ s.1.length ∧ HasWinningStrategyIFrom (s.1.take k₀) A :=
          Nat.find_spec hex
        winI (s.1.take k₀) hk₀.2.2 s
      else
        σp s
    refine ⟨σ, fun x hx => ?_⟩
    by_cases hexX : ∃ k : ℕ, p.length ≤ k ∧ HasWinningStrategyIFrom (Stream'.take k x) A
    · let k₀ := Nat.find hexX
      have hk₀ : p.length ≤ k₀ ∧ HasWinningStrategyIFrom (Stream'.take k₀ x) A :=
        Nat.find_spec hexX
      have hmin : ∀ j : ℕ, j < k₀ →
          ¬ (p.length ≤ j ∧ HasWinningStrategyIFrom (Stream'.take j x) A) :=
        fun j hj => Nat.find_min hexX hj
      apply hwinI (Stream'.take k₀ x) hk₀.2 x
      refine ⟨by simp [streamTake_length], fun m hm hev => ?_⟩
      have hm' : k₀ ≤ m := by simpa [streamTake_length] using hm
      have hpm : p.length ≤ m := le_trans hk₀.1 hm'
      have hstep := hx.2 m hpm hev
      have hexS : ∃ k : ℕ, p.length ≤ k ∧ k ≤ (Stream'.take m x).length ∧
          HasWinningStrategyIFrom ((Stream'.take m x).take k) A := by
        refine ⟨k₀, hk₀.1, by simpa [streamTake_length] using hm', ?_⟩
        rw [streamTake_take, Nat.min_eq_right hm']
        exact hk₀.2
      have hfind : Nat.find hexS = k₀ := by
        rw [Nat.find_eq_iff]
        refine ⟨⟨hk₀.1, by simpa [streamTake_length] using hm',
          by rw [streamTake_take, Nat.min_eq_right hm']; exact hk₀.2⟩, ?_⟩
        intro j hj ⟨hjp, hjm, hjw⟩
        have hjm' : j ≤ m := by simpa [streamTake_length] using hjm
        rw [streamTake_take, Nat.min_eq_right hjm'] at hjw
        exact hmin j hj ⟨hjp, hjw⟩
      rw [hstep]
      simp only [σ, dite_eq_left hexS]
      have htake : (Stream'.take m x).take (Nat.find hexS) = Stream'.take k₀ x := by
        rw [hfind, streamTake_take, Nat.min_eq_right hm']
      have hcongr : ∀ (q₁ q₂ : List α) (h1 : HasWinningStrategyIFrom q₁ A)
          (h2 : HasWinningStrategyIFrom q₂ A), q₁ = q₂ →
          winI q₁ h1 ⟨Stream'.take m x, by simpa [streamTake_length] using hev⟩ =
            winI q₂ h2 ⟨Stream'.take m x, by simpa [streamTake_length] using hev⟩ := by
        rintro q _ h1 h2 rfl
        rfl
      exact hcongr _ _ _ _ htake
    · have hallL : ∀ k : ℕ, p.length ≤ k → Stream'.take k x ∈ L := by
        intro k hk hwin
        exact hexX ⟨k, hk, hwin⟩
      have hconsP : ConsistentIFrom p σp x := by
        refine ⟨hx.1, fun m hm hev => ?_⟩
        have hstep := hx.2 m hm hev
        have hnoS : ¬ ∃ k : ℕ, p.length ≤ k ∧ k ≤ (Stream'.take m x).length ∧
            HasWinningStrategyIFrom ((Stream'.take m x).take k) A := by
          rintro ⟨k, hpk, hkm, hkw⟩
          have hkm' : k ≤ m := by simpa [streamTake_length] using hkm
          rw [streamTake_take, Nat.min_eq_right hkm'] at hkw
          exact hexX ⟨k, hpk, hkw⟩
        rw [hstep]
        simp only [σ, dite_eq_right hnoS]
      have hxB : x ∈ B := hσp x hconsP
      have hmemFn : x ∈ F n := by
        apply mem_of_forall_not_mem_avoids (hF n) (p.length + 1)
        intro k hk hav
        apply hxB
        refine ⟨k, ?_, hallL k (by omega), hav⟩
        simp only [streamTake_length]
        omega
      exact Set.mem_iUnion.mpr ⟨n, hmemFn⟩
  · obtain ⟨τ, hτ⟩ := hII
    refine ⟨τ, fun x hx => ?_⟩
    have hnotB : x ∉ B := hτ x hx
    simp only [B, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hnotB
    obtain ⟨k, hlt, hL, hav⟩ := hnotB
    exact ⟨k, by simpa [streamTake_length] using hlt, hL, hav⟩

/-- Left-to-right stage/checkpoint tracker for Wolfe's Player II strategy. -/
noncomputable def wolfeState (L : Set (List α)) (F : ℕ → Set (ℕ → α)) (s : List α) :
    ℕ × List α := by
  classical
  exact s.reverseRecOn (0, []) fun p a st =>
    if p ++ [a] ∈ L ∧ p ++ [a] ∈ Avoids (F st.1) then
      (st.1 + 1, p ++ [a])
    else
      st

theorem wolfeState_nil (L : Set (List α)) (F : ℕ → Set (ℕ → α)) :
    wolfeState L F [] = (0, []) := by
  unfold wolfeState
  simp

theorem wolfeState_concat (L : Set (List α)) (F : ℕ → Set (ℕ → α)) (p : List α) (a : α) :
    wolfeState L F (p ++ [a]) =
      letI := Classical.propDecidable
      if p ++ [a] ∈ L ∧ p ++ [a] ∈ Avoids (F (wolfeState L F p).1) then
        ((wolfeState L F p).1 + 1, p ++ [a])
      else
        wolfeState L F p := by
  unfold wolfeState
  simp only [List.reverseRecOn_concat]
  split_ifs <;> rfl

end WolfeHelpers

section WolfeDeterminacy

variable {α : Type*} [TopologicalSpace α] [DiscreteTopology α]

/-- **Wolfe's Determinacy Theorem ($\Sigma^0_2$ / $F_\sigma$ Games)** (Wolfe 1955): every
countable union of closed sets `⋃ n : ℕ, F n` in `ℕ → α` is determined. -/
theorem wolfe_sigmaTwo_determinacy {F : ℕ → Set (ℕ → α)} (hF : ∀ n : ℕ, IsClosed (F n)) :
    IsDetermined (⋃ n : ℕ, F n) := by
  by_cases hI : HasWinningStrategyI (⋃ n : ℕ, F n)
  · exact Or.inl hI
  · right
    classical
    let A : Set (ℕ → α) := ⋃ n : ℕ, F n
    let L : Set (List α) := { p | ¬ HasWinningStrategyIFrom p A }
    have hnilL : ([] : List α) ∈ L := by
      show ¬ HasWinningStrategyIFrom [] A
      rwa [hasWinningStrategyIFrom_nil]
    let τStep : ∀ (n : ℕ) (p : List α), p ∈ L → StrategyII α :=
      fun n p hp => Classical.choose (wolfe_avoid_step hF n hp)
    have hτStep : ∀ (n : ℕ) (p : List α) (hp : p ∈ L) (x : ℕ → α),
        ConsistentIIFrom p (τStep n p hp) x →
        ∃ k : ℕ, p.length < k ∧ Stream'.take k x ∈ L ∧ Stream'.take k x ∈ Avoids (F n) :=
      fun n p hp => Classical.choose_spec (wolfe_avoid_step hF n hp)
    let τ : StrategyII α := fun s =>
      let st := wolfeState L F s.1
      if hp : st.2 ∈ L then
        τStep st.1 st.2 hp s
      else
        s.1.head (by intro hempty; have hs := s.2; simp [hempty] at hs)
    refine ⟨τ, (isWinningStrategyII_iff_consistentII A τ).mpr fun x hx => ?_⟩
    let st : ℕ → ℕ × List α := fun k => wolfeState L F (Stream'.take k x)
    have hst_zero : st 0 = (0, []) := by
      simp [st, streamTake_zero, wolfeState_nil]
    have hst_succ : ∀ k : ℕ,
        st (k + 1) =
          if Stream'.take (k + 1) x ∈ L ∧ Stream'.take (k + 1) x ∈ Avoids (F (st k).1) then
            ((st k).1 + 1, Stream'.take (k + 1) x)
          else
            st k := by
      intro k
      simp only [st, streamTake_succ, wolfeState_concat]
      split_ifs <;> rfl
    have hst_inL : ∀ k : ℕ, (st k).2 ∈ L := by
      intro k
      induction k with
      | zero => simpa [hst_zero] using hnilL
      | succ k ih =>
        rw [hst_succ k]
        split_ifs with hcond
        · exact hcond.1
        · exact ih
    have hst_step_le : ∀ k : ℕ, (st k).1 ≤ (st (k + 1)).1 ∧ (st (k + 1)).1 ≤ (st k).1 + 1 := by
      intro k
      rw [hst_succ k]
      split_ifs <;> omega
    have hst_mono : ∀ {a b : ℕ}, a ≤ b → (st a).1 ≤ (st b).1 := by
      intro a b hab
      induction b with
      | zero =>
        have ha : a = 0 := Nat.eq_zero_of_le_zero hab
        subst ha
        exact le_rfl
      | succ b ih =>
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact le_rfl
        · exact le_trans (ih (Nat.lt_succ_iff.mp hlt)) (hst_step_le b).1
    have hreach : ∀ N : ℕ, ∃ k : ℕ, (st k).1 = N := by
      intro N
      induction N with
      | zero => exact ⟨0, by simp [hst_zero]⟩
      | succ N ih =>
        obtain ⟨k₀, hk₀, hk₀_min⟩ :
            ∃ k₀ : ℕ, (st k₀).1 = N ∧ ∀ j : ℕ, j < k₀ → (st j).1 ≠ N :=
          ⟨Nat.find ih, Nat.find_spec ih, fun j hj => Nat.find_min ih hj⟩
        have hp₀ : (st k₀).2 = Stream'.take k₀ x := by
          cases k₀ with
          | zero => simp [hst_zero, streamTake_zero]
          | succ j =>
            have hj_ne : (st j).1 ≠ N := hk₀_min j (Nat.lt_succ_self j)
            have hstep_eq : st (j + 1) = ((st j).1 + 1, Stream'.take (j + 1) x) := by
              rw [hst_succ j] at hk₀ ⊢
              split_ifs with hcond
              · rfl
              · simp [hcond] at hk₀
                exact False.elim (hj_ne hk₀)
            simpa using congrArg Prod.snd hstep_eq
        by_contra hno
        have hconst_fst : ∀ k : ℕ, k₀ ≤ k → (st k).1 = N := by
          intro k hk
          induction k with
          | zero =>
            have hk0 : k₀ = 0 := Nat.eq_zero_of_le_zero hk
            subst hk0
            exact hk₀
          | succ k ihk =>
            rcases eq_or_lt_of_le hk with rfl | hlt
            · exact hk₀
            · have hk_eq : (st k).1 = N := ihk (Nat.lt_succ_iff.mp hlt)
              have hle := hst_step_le k
              rw [hk_eq] at hle
              rcases le_or_gt (st (k + 1)).1 N with hleN | hgtN
              · omega
              · exfalso
                exact hno ⟨k + 1, by omega⟩
        have hconst : ∀ k : ℕ, k₀ ≤ k → st k = (N, Stream'.take k₀ x) := by
          intro k hk
          induction k with
          | zero =>
            have hk0 : k₀ = 0 := Nat.eq_zero_of_le_zero hk
            subst hk0
            exact Prod.ext hk₀ hp₀
          | succ k ihk =>
            rcases eq_or_lt_of_le hk with rfl | hlt
            · exact Prod.ext hk₀ hp₀
            · have hprev : st k = (N, Stream'.take k₀ x) := ihk (Nat.lt_succ_iff.mp hlt)
              have hnext_fst : (st (k + 1)).1 = N := hconst_fst (k + 1) (Nat.le_of_lt hlt)
              rw [hst_succ k] at hnext_fst ⊢
              split_ifs with hcond
              · rw [hprev] at hcond
                simp [hprev, hcond] at hnext_fst
              · exact hprev
        have hp₀L : Stream'.take k₀ x ∈ L := hp₀ ▸ hst_inL k₀
        have hcons : ConsistentIIFrom (Stream'.take k₀ x) (τStep N (Stream'.take k₀ x) hp₀L) x := by
          refine ⟨by simp [streamTake_length], fun m hm hod => ?_⟩
          have hm' : k₀ ≤ m := by simpa [streamTake_length] using hm
          have hstep := hx m hod
          have hstm : wolfeState L F (Stream'.take m x) = (N, Stream'.take k₀ x) := hconst m hm'
          rw [hstep]
          simp only [τ]
          change (if hp : (wolfeState L F (Stream'.take m x)).2 ∈ L then
              τStep (wolfeState L F (Stream'.take m x)).1 (wolfeState L F (Stream'.take m x)).2 hp
                ⟨Stream'.take m x, by simpa [streamTake_length] using hod⟩
            else _) = _
          simp only [hstm, dite_eq_left hp₀L]
        obtain ⟨k, hlt, hkL, hkav⟩ := hτStep N (Stream'.take k₀ x) hp₀L x hcons
        have hlt' : k₀ < k := by simpa [streamTake_length] using hlt
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
        have hjk₀ : k₀ ≤ j := by omega
        have hstj : st j = (N, Stream'.take k₀ x) := hconst j hjk₀
        have hnext := hst_succ j
        rw [hstj] at hnext
        have hcond : Stream'.take (j + 1) x ∈ L ∧ Stream'.take (j + 1) x ∈ Avoids (F N) :=
          ⟨hkL, hkav⟩
        rw [ite_eq_left hcond] at hnext
        have hN1 : (st (j + 1)).1 = N + 1 := congrArg Prod.fst hnext
        exact hno ⟨j + 1, hN1⟩
    simp only [A, Set.mem_iUnion, not_exists]
    intro N
    have hexN : ∃ k : ℕ, (st k).1 = N + 1 := hreach (N + 1)
    let k₁ := Nat.find hexN
    have hk₁ : (st k₁).1 = N + 1 := Nat.find_spec hexN
    have hk₁_pos : k₁ ≠ 0 := by
      intro h0
      rw [h0, hst_zero] at hk₁
      exact Nat.noConfusion hk₁
    obtain ⟨j, hj⟩ : ∃ j, k₁ = j + 1 := Nat.exists_eq_succ_of_ne_zero hk₁_pos
    have hj_lt : (st j).1 ≠ N + 1 := Nat.find_min hexN (by omega)
    have hle := hst_step_le j
    rw [← hj, hk₁] at hle
    have hj_eq : (st j).1 = N := by omega
    have hcond : Stream'.take (j + 1) x ∈ L ∧ Stream'.take (j + 1) x ∈ Avoids (F N) := by
      by_contra hnot
      have hnext := hst_succ j
      rw [hj_eq, ite_eq_right hnot] at hnext
      have hEq : (st (j + 1)).1 = N := by rw [hnext, hj_eq]
      rw [← hj, hk₁] at hEq
      omega
    exact not_mem_of_streamTake_mem_avoids hcond.2

/-- **Wolfe's Determinacy Theorem ($\Pi^0_2$ / $G_\delta$ Games)** (Wolfe 1955): every countable
intersection of open sets `⋂ n : ℕ, U n` in `ℕ → α` is determined. -/
theorem wolfe_piTwo_determinacy {U : ℕ → Set (ℕ → α)} (hU : ∀ n : ℕ, IsOpen (U n)) :
    IsDetermined (⋂ n : ℕ, U n) := by
  apply isDetermined_of_forall_shiftCompl
  intro a
  have heq : { y : ℕ → α | Stream'.appendStream' [a] y ∉ ⋂ n : ℕ, U n } =
      ⋃ n : ℕ, (fun (y : ℕ → α) (k : ℕ) => Stream'.appendStream' [a] y k) ⁻¹' (U n)ᶜ := by
    ext y
    change (fun k : ℕ => Stream'.appendStream' [a] y k) ∉ ⋂ n : ℕ, U n ↔ _
    simp
  rw [heq]
  exact wolfe_sigmaTwo_determinacy fun n =>
    (hU n).isClosed_compl.preimage (continuous_appendStream' [a])

/-- Every $G_\delta$ payoff set (`IsGδ`) in `ℕ → α` is determined. -/
theorem wolfe_isGδ_determinacy {A : Set (ℕ → α)} (hA : IsGδ A) : IsDetermined A := by
  obtain ⟨U, hU, rfl⟩ := isGδ_iff_eq_iInter_nat.mp hA
  exact wolfe_piTwo_determinacy hU

end WolfeDeterminacy

section Corollaries

variable {α : Type*} [TopologicalSpace α] [DiscreteTopology α]

/-- Every open set in `ℕ → α` (with discrete `α`, even uncountable) is a countable union of clopen
sets. -/
theorem isOpen_eq_iUnion_isClopen {U : Set (ℕ → α)} (hU : IsOpen U) :
    ∃ C : ℕ → Set (ℕ → α), (∀ k : ℕ, IsClopen (C k)) ∧ U = ⋃ k : ℕ, C k := by
  let C : ℕ → Set (ℕ → α) := fun k => { x | ∀ y : ℕ → α, Stream'.take k y = Stream'.take k x → y ∈ U }
  refine ⟨C, fun k => ⟨?_, ?_⟩, ?_⟩
  · rw [← isOpen_compl_iff, isOpen_pi_discrete_iff]
    intro x hx
    refine ⟨k, fun y hy hmem => hx fun z hz => hmem z (hz.trans hy.symm)⟩
  · rw [isOpen_pi_discrete_iff]
    intro x hx
    refine ⟨k, fun y hy z hz => hx z (hz.trans hy)⟩
  · ext x
    simp only [Set.mem_iUnion, C, Set.mem_ofPred_eq]
    constructor
    · intro hx
      exact isOpen_pi_discrete_iff.mp hU x hx
    · rintro ⟨k, hk⟩
      exact hk x rfl

/-- Every intersection `F ∩ U` of a closed set and an open set in `ℕ → α` is determined. -/
theorem isDetermined_inter_of_isClosed_isOpen {F U : Set (ℕ → α)}
    (hF : IsClosed F) (hU : IsOpen U) : IsDetermined (F ∩ U) := by
  obtain ⟨C, hC, rfl⟩ := isOpen_eq_iUnion_isClopen hU
  rw [Set.inter_iUnion]
  exact wolfe_sigmaTwo_determinacy fun k => hF.inter (hC k).isClosed

/-- Every difference `F₁ \ F₂` of two closed sets ($D_2(\Pi^0_1)$) in `ℕ → α` is determined. -/
theorem isDetermined_diff_of_isClosed {F₁ F₂ : Set (ℕ → α)}
    (hF₁ : IsClosed F₁) (hF₂ : IsClosed F₂) : IsDetermined (F₁ \ F₂) := by
  rw [Set.sdiff_eq]
  exact isDetermined_inter_of_isClosed_isOpen hF₁ hF₂.isOpen_compl

/-- Every union `F ∪ U` of a closed set and an open set in `ℕ → α` is determined. -/
theorem isDetermined_union_of_isClosed_isOpen {F U : Set (ℕ → α)}
    (hF : IsClosed F) (hU : IsOpen U) : IsDetermined (F ∪ U) := by
  obtain ⟨C, hC, rfl⟩ := isOpen_eq_iUnion_isClopen hU
  let G : ℕ → Set (ℕ → α)
    | 0 => F
    | k + 1 => C k
  have heq : F ∪ ⋃ k : ℕ, C k = ⋃ n : ℕ, G n := by
    ext x
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (hx | ⟨k, hk⟩)
      · exact ⟨0, hx⟩
      · exact ⟨k + 1, hk⟩
    · rintro ⟨n, hn⟩
      cases n with
      | zero => exact Or.inl hn
      | succ k => exact Or.inr ⟨k, hn⟩
  rw [heq]
  exact wolfe_sigmaTwo_determinacy fun n => by
    cases n with
    | zero => exact hF
    | succ k => exact (hC k).isClosed

/-- Every locally closed set in `ℕ → α` is determined. -/
theorem isDetermined_isLocallyClosed {A : Set (ℕ → α)} (hA : IsLocallyClosed A) :
    IsDetermined A := by
  obtain ⟨U, F, hU, hF, rfl⟩ := hA
  rw [Set.inter_comm]
  exact isDetermined_inter_of_isClosed_isOpen hF hU

/-- Every countable union of locally closed sets (in particular, every finite Boolean combination
of open and closed sets, written in disjunctive normal form) in `ℕ → α` is determined. -/
theorem isDetermined_iUnion_isLocallyClosed {A : ℕ → Set (ℕ → α)}
    (hA : ∀ n : ℕ, IsLocallyClosed (A n)) : IsDetermined (⋃ n : ℕ, A n) := by
  have hFσ : ∀ n : ℕ, ∃ C : ℕ → Set (ℕ → α), (∀ k, IsClosed (C k)) ∧ A n = ⋃ k, C k := by
    intro n
    obtain ⟨U, F, hU, hF, hEq⟩ := hA n
    obtain ⟨C, hC, rfl⟩ := isOpen_eq_iUnion_isClopen hU
    refine ⟨fun k => C k ∩ F, fun k => (hC k).isClosed.inter hF, ?_⟩
    rw [hEq, Set.iUnion_inter]
  choose C hC hEq using hFσ
  have hU : (⋃ n : ℕ, A n) = ⋃ m : ℕ, C (Nat.unpair m).1 (Nat.unpair m).2 := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨n, hx⟩
      rw [hEq n, Set.mem_iUnion] at hx
      obtain ⟨k, hk⟩ := hx
      exact ⟨Nat.pair n k, by simpa [Nat.unpair_pair] using hk⟩
    · rintro ⟨m, hm⟩
      refine ⟨(Nat.unpair m).1, ?_⟩
      rw [hEq, Set.mem_iUnion]
      exact ⟨(Nat.unpair m).2, hm⟩
  rw [hU]
  exact wolfe_sigmaTwo_determinacy fun m => hC (Nat.unpair m).1 (Nat.unpair m).2

end Corollaries

end TruthMines.Core.SetTheory.DescriptiveDeterminacy
