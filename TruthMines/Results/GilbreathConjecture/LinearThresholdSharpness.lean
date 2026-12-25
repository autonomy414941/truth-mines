module

public import TruthMines.Results.GilbreathConjecture.CroftBoundedGapPhaseTransition
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.BorelCantelli

/-!
# Linear-Growth Threshold Sharpness for Chase–Hunter–Tao's Random Gilbreath Theorem

Zachary Chase, Zach Hunter, and Terence Tao (*Gilbreath's conjecture: a Cramér random model and a
deterministic analysis*, `arXiv:2607.08712v1`, July 2026, Theorem 1.3) proved that for every
`ε > 0` there exists `δ > 0` such that if independent non-negative integer random variables
`a_1, a_2, ...` satisfy (i) almost surely `a_n ≤ δ n` eventually and (ii) eventually
`P(a_n ∈ A) ≤ 1 - ε` for every `2`-separated `A ⊆ ℤ`, then almost surely the Gilbreath left
diagonal `a_{(n-1, 1)}` lies in `{0, 1}` for all sufficiently large `n`.

In **§1.2**, **Remark 1.5**, and **Remark 4.5**, Chase, Hunter, and Tao explicitly posed narrowing
the exponential-vs.-linear gap between their lower threshold `δ n` and their only proved breakdown
rate `2^{n+1}`:
- §1.2: *"The hypothesis (i) asserts that the `a_n` do not grow at a linear or faster rate. We
  suspect that this is the threshold growth behavior, but can only prove that the theorem breaks
  down once the `a_n` grow exponentially; see Remark 4.5."*
- Remark 1.5: *"Unfortunately, we were not able to locate a more rigorous support for this belief;
  we can only show the much weaker claim that one cannot replace `δ n` by any quantity that is at
  least than `2^{n+1}` (see Remark 4.5)."*
- Remark 4.5: *"It is surprisingly difficult to narrow the gap between the lower bound `δ n` and
  the upper bound `2^{n+1}` significantly; this is related to our poor understanding of the
  sequence `c_i`. However, we believe that the lower bound is closer to the truth."*

This module **settles the linear-threshold conjecture** by collapsing the breakdown upper bound
from `2^{n+1}` all the way down to `(1/2 + o(1)) n` (`linearCeiling n = n / 2 + 2 * Nat.sqrt n + 3`),
matching Chase–Hunter–Tao's `δ n` threshold up to the constant factor:

1. **Right-Diagonal Dominance Inequality (`term_le_gilbreathEntry_add_rightDiag_sum`)**: for every
   sequence `a : ℕ → ℕ` and every `m : ℕ`,
   `a m ≤ gilbreathEntry a m 0 + (rightDiag a m).sum`.
2. **Exact `𝔽₂` Right-Diagonal Bijection & Complement Half-Space Bound
   (`rightDiagBinEquiv`, `card_lowRightDiagFinset_mul_2_ge`)**: `a ↦ rightDiag a m` restricts to an
   exact bijection `(Fin m → Fin 2) ≃ (Fin m → Fin 2)` on binary inputs, and output complementation
   `w_k ↦ 1 - w_k` pairs right-diagonal sums `s` and `m - s`, proving that at least half (`2^{m-1}`
   of `2^m`) of all binary vectors of length `m` have right-diagonal sum `≤ m / 2`.
3. **Measure-Theoretic Independent Process Breaking Gilbreath at Slope `1/2 + o(1)`
   (`chase_hunter_tao_linear_threshold_sharpness`)**: for every `0 < ε < 1/2` (which we also prove
   in `eps_of_2_separated_le_half` is the maximal feasible anti-concentration range), constructs an
   explicit product probability measure `μ = Measure.infinitePi ...` on `Ω = ℕ → Fin 3` and
   independent random variables `X : ℕ → Ω → ℕ` satisfying:
   - `ProbabilityTheory.iIndepFun X μ`;
   - pointwise linear bound `X i ω ≤ (i + 1) / 2 + 2 * Nat.sqrt (i + 1) + 3` for **all** `i, ω`
     (hence `X i ω ≤ η (i + 1)` eventually for every `η > 1/2`);
   - uniform `2`-separated anti-concentration `(μ {ω | X i ω ∈ A}).toReal ≤ 1 - ε` for **all** `i`
     and every `2`-separated `A ⊆ ℕ`;
   - almost-sure infinite failure `μ {ω | ∀ N, ∃ n ≥ N, 3 ≤ gilbreathEntry (fun k => X k ω) n 0} = 1`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.GilbreathConjecture

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

/-! ## 1. Right-diagonal dominance and block-isolated sum decomposition -/

/-- One-step right-diagonal dominance: a newly appended entry `x` is bounded above by the last
element of `stepRightDiag R x` plus the sum of the preceding right diagonal `R`. -/
theorem le_add_stepRightDiag_getLast (R : List ℕ) (x : ℕ) :
    x ≤ (stepRightDiag R x).getLast (stepRightDiag_ne_nil R x) + R.sum := by
  induction R generalizing x with
  | nil =>
    simp
  | cons r rs ih =>
    have hlast :
        (stepRightDiag (r :: rs) x).getLast (stepRightDiag_ne_nil (r :: rs) x) =
          (stepRightDiag rs (absDiff r x)).getLast (stepRightDiag_ne_nil rs (absDiff r x)) := by
      simp only [stepRightDiag_cons]
      exact List.getLast_cons (stepRightDiag_ne_nil rs (absDiff r x))
    rw [hlast, List.sum_cons]
    have hih := ih (absDiff r x)
    have htri : x ≤ r + absDiff r x := by dsimp [absDiff]; omega
    omega

/-- **Right-Diagonal Dominance Inequality**: for every `a : ℕ → ℕ` and `m : ℕ`,
`a m ≤ gilbreathEntry a m 0 + (rightDiag a m).sum`. -/
theorem term_le_gilbreathEntry_add_rightDiag_sum (a : ℕ → ℕ) (m : ℕ) :
    a m ≤ gilbreathEntry a m 0 + (rightDiag a m).sum := by
  have hstep := le_add_stepRightDiag_getLast (rightDiag a m) (a m)
  have hlast :
      (stepRightDiag (rightDiag a m) (a m)).getLast
          (stepRightDiag_ne_nil (rightDiag a m) (a m)) =
        gilbreathEntry a m 0 :=
    rightDiag_succ_getLast a m (stepRightDiag_ne_nil (rightDiag a m) (a m))
  rwa [hlast] at hstep

/-- Horizontal translation invariance of the Gilbreath triangle. -/
theorem gilbreathEntry_add_col (a : ℕ → ℕ) (L r c : ℕ) :
    gilbreathEntry a r (L + c) = gilbreathEntry (fun j => a (L + j)) r c := by
  induction r generalizing c with
  | zero => rfl
  | succ r ih =>
    simp only [gilbreathEntry_succ]
    have h1 : L + c + 1 = L + (c + 1) := by omega
    rw [h1, ih c, ih (c + 1)]

/-- **Block-Isolated Right-Diagonal Sum Bound**: splitting `(a_0, ..., a_{L+m-1})` into an arbitrary
prefix of length `L` bounded by `B` and a suffix `(a_L, ..., a_{L+m-1})` of length `m` isolates all
dependence on `(a_0, ..., a_{L-1})` into an additive `L * B` error term:
`(rightDiag a (L + m)).sum ≤ (rightDiag (fun j => a (L + j)) m).sum + L * B`. -/
theorem rightDiag_add_sum_le (a : ℕ → ℕ) (L m B : ℕ)
    (hB : ∀ j : ℕ, j < L + m → a j ≤ B) :
    (rightDiag a (L + m)).sum ≤ (rightDiag (fun j => a (L + j)) m).sum + L * B := by
  have hsum_comm :
      (rightDiag a (L + m)).sum =
        ∑ k : Fin (m + L), gilbreathEntry a k.1 (L + m - 1 - k.1) := by
    rw [rightDiag_eq_ofFn a (L + m), List.sum_ofFn]
    exact Fintype.sum_equiv (finCongr (Nat.add_comm L m)) _ _ (fun _ => rfl)
  rw [hsum_comm, Fin.sum_univ_add]
  have htop :
      (∑ k : Fin m, gilbreathEntry a (Fin.castAdd L k).1 (L + m - 1 - (Fin.castAdd L k).1)) =
        (rightDiag (fun j => a (L + j)) m).sum := by
    rw [rightDiag_eq_ofFn (fun j => a (L + j)) m, List.sum_ofFn]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hk_lt : k.1 < m := k.2
    have hsub : L + m - 1 - k.1 = L + (m - 1 - k.1) := by omega
    simp only [Fin.val_castAdd]
    rw [hsub, gilbreathEntry_add_col]
  have hbot :
      (∑ i : Fin L, gilbreathEntry a (Fin.natAdd m i).1 (L + m - 1 - (Fin.natAdd m i).1)) ≤
        L * B := by
    calc
      (∑ i : Fin L, gilbreathEntry a (Fin.natAdd m i).1 (L + m - 1 - (Fin.natAdd m i).1))
        ≤ ∑ _i : Fin L, B := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          have hi_lt : i.1 < L := i.2
          refine gilbreathEntry_le_of_le (fun j _ hj => hB j ?_)
          simp only [Fin.val_natAdd] at hj
          omega
      _ = L * B := by simp
  omega

/-! ## 2. Exact `𝔽₂` right-diagonal bijection and complement half-space bound -/

/-- Binary absolute difference (`XOR`) on `Fin 2`. -/
def xorBin (r x : Fin 2) : Fin 2 :=
  ⟨absDiff r.1 x.1, by have := r.2; have := x.2; dsimp [absDiff]; omega⟩

@[simp]
theorem xorBin_val (r x : Fin 2) : (xorBin r x).1 = absDiff r.1 x.1 := rfl

theorem xorBin_involutive_right (y x : Fin 2) : xorBin (xorBin y x) x = y := by
  rcases y with ⟨yv, hy⟩
  rcases x with ⟨xv, hx⟩
  ext
  dsimp [xorBin, absDiff]
  omega

/-- Typed binary one-step right-diagonal transition `(Fin m → Fin 2) → Fin 2 → (Fin (m + 1) → Fin 2)`. -/
def stepBin : {m : ℕ} → (Fin m → Fin 2) → Fin 2 → (Fin (m + 1) → Fin 2)
  | 0, _, x => fun _ => x
  | _ + 1, R, x => @Fin.cons _ (fun _ => Fin 2) x (stepBin (fun i => R i.succ) (xorBin (R 0) x))

/-- Explicit inverse of `stepBin`. -/
def unstepBin : {m : ℕ} → (Fin (m + 1) → Fin 2) → (Fin m → Fin 2) × Fin 2
  | 0, W => (Fin.elim0, W 0)
  | _ + 1, W =>
      let p := unstepBin (fun i => W i.succ)
      (@Fin.cons _ (fun _ => Fin 2) (xorBin p.2 (W 0)) p.1, W 0)

theorem unstepBin_stepBin {m : ℕ} (R : Fin m → Fin 2) (x : Fin 2) :
    unstepBin (stepBin R x) = (R, x) := by
  induction m generalizing x with
  | zero =>
    ext i
    · exact Fin.elim0 i
    · rfl
  | succ m ih =>
    dsimp [stepBin, unstepBin]
    have htail : (fun i : Fin (m + 1) =>
        @Fin.cons (m + 1) (fun _ => Fin 2) x
          (stepBin (fun j => R j.succ) (xorBin (R 0) x)) i.succ) =
        stepBin (fun j => R j.succ) (xorBin (R 0) x) := by
      funext i; rfl
    have hhead : @Fin.cons (m + 1) (fun _ => Fin 2) x
        (stepBin (fun j => R j.succ) (xorBin (R 0) x)) 0 = x := rfl
    rw [htail, hhead, ih]
    dsimp only
    rw [xorBin_involutive_right]
    ext i
    · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> rfl
    · rfl

theorem stepBin_unstepBin {m : ℕ} (W : Fin (m + 1) → Fin 2) :
    stepBin (unstepBin W).1 (unstepBin W).2 = W := by
  induction m with
  | zero =>
    funext i
    have hi : i = 0 := Fin.eq_zero i
    subst hi; rfl
  | succ m ih =>
    dsimp [unstepBin, stepBin]
    have hhead :
        @Fin.cons m (fun _ => Fin 2)
          (xorBin (unstepBin (fun j => W j.succ)).2 (W 0))
          (unstepBin (fun j => W j.succ)).1 0 =
        xorBin (unstepBin (fun j => W j.succ)).2 (W 0) := rfl
    have h0 : xorBin (xorBin (unstepBin (fun i => W i.succ)).2 (W 0)) (W 0) =
        (unstepBin (fun i => W i.succ)).2 :=
      xorBin_involutive_right _ _
    have htail : (fun i : Fin m =>
        @Fin.cons m (fun _ => Fin 2)
          (xorBin (unstepBin (fun j => W j.succ)).2 (W 0))
          (unstepBin (fun j => W j.succ)).1 i.succ) =
        (unstepBin (fun j => W j.succ)).1 := by
      funext i; rfl
    rw [hhead, htail, h0, ih]
    funext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> rfl

/-- Exact bijection `(Fin m → Fin 2) × Fin 2 ≃ (Fin (m + 1) → Fin 2)` induced by `stepBin`. -/
def stepBinEquiv (m : ℕ) : ((Fin m → Fin 2) × Fin 2) ≃ (Fin (m + 1) → Fin 2) where
  toFun p := stepBin p.1 p.2
  invFun := unstepBin
  left_inv p := unstepBin_stepBin p.1 p.2
  right_inv := stepBin_unstepBin

/-- `stepBin` agrees entrywise with `stepRightDiag` via `List.ofFn`. -/
theorem ofFn_stepBin {m : ℕ} (R : Fin m → Fin 2) (x : Fin 2) :
    List.ofFn (fun k : Fin (m + 1) => (stepBin R x k).1) =
      stepRightDiag (List.ofFn (fun k : Fin m => (R k).1)) x.1 := by
  induction m generalizing x with
  | zero =>
    simp [stepBin]
  | succ m ih =>
    conv_lhs => rw [List.ofFn_succ]
    conv_rhs => rw [List.ofFn_succ]
    simp only [stepBin, Fin.cons_zero, Fin.cons_succ, stepRightDiag_cons]
    congr 1
    rw [← xorBin_val (R 0) x, ← ih (fun i => R i.succ) (xorBin (R 0) x)]

/-- Splitting `(Fin (m + 1) → Fin 2)` into its length-`m` prefix and final coordinate `Fin.last m`. -/
def splitLastEquiv (m : ℕ) : (Fin (m + 1) → Fin 2) ≃ (Fin m → Fin 2) × Fin 2 where
  toFun v := (Fin.init v, v (Fin.last m))
  invFun p := Fin.snoc p.1 p.2
  left_inv v := Fin.snoc_init_self v
  right_inv := fun ⟨_, _⟩ => by
    ext _
    · simp
    · simp

/-- **Exact `𝔽₂` Right-Diagonal Bijection**: mapping a binary vector `v : Fin m → Fin 2` to its
Gilbreath right diagonal of length `m` is a bijection `(Fin m → Fin 2) ≃ (Fin m → Fin 2)`. -/
def rightDiagBinEquiv : (m : ℕ) → (Fin m → Fin 2) ≃ (Fin m → Fin 2)
  | 0 => Equiv.refl _
  | m + 1 =>
      (splitLastEquiv m).trans
        ((Equiv.prodCongr (rightDiagBinEquiv m) (Equiv.refl (Fin 2))).trans (stepBinEquiv m))

/-- Canonical extension of `v : Fin m → Fin 2` by zeros to `ℕ → ℕ`. -/
def extendBinVec {m : ℕ} (v : Fin m → Fin 2) (j : ℕ) : ℕ :=
  if hj : j < m then (v ⟨j, hj⟩).1 else 0

/-- `rightDiag` depends only on the first `m` terms of `a`. -/
theorem rightDiag_congr {a b : ℕ → ℕ} {m : ℕ} (hab : ∀ j < m, a j = b j) :
    rightDiag a m = rightDiag b m := by
  rw [rightDiag_eq_ofFn, rightDiag_eq_ofFn]
  congr 1; funext k
  refine gilbreathEntry_congr (fun j _ hj2 => hab j ?_)
  have := k.2; omega

/-- `rightDiagBinEquiv m v` computes the exact Gilbreath right diagonal `rightDiag (extendBinVec v) m`. -/
theorem ofFn_rightDiagBinEquiv (m : ℕ) (v : Fin m → Fin 2) :
    List.ofFn (fun k : Fin m => (rightDiagBinEquiv m v k).1) =
      rightDiag (extendBinVec v) m := by
  induction m with
  | zero =>
    simp [rightDiagBinEquiv]
  | succ m ih =>
    have hsucc : rightDiagBinEquiv (m + 1) v =
        stepBin (rightDiagBinEquiv m (Fin.init v)) (v (Fin.last m)) := by
      simp [rightDiagBinEquiv, splitLastEquiv, stepBinEquiv]
    rw [hsucc, ofFn_stepBin, ih (Fin.init v), rightDiag_succ]
    have hpref : rightDiag (extendBinVec (Fin.init v)) m =
        rightDiag (extendBinVec v) m := by
      refine rightDiag_congr (fun j hj => ?_)
      simp only [extendBinVec, hj, Nat.lt_succ_of_lt hj, ↓reduceDIte, Fin.init]
      rfl
    have hlast : (v (Fin.last m)).1 = extendBinVec v m := by
      simp [extendBinVec, Fin.last]
    rw [hpref, hlast]

/-- Sum of `rightDiag (extendBinVec v) m` equals `∑ k : Fin m, (rightDiagBinEquiv m v k).1`. -/
theorem rightDiag_extendBinVec_sum (m : ℕ) (v : Fin m → Fin 2) :
    (rightDiag (extendBinVec v) m).sum = ∑ k : Fin m, (rightDiagBinEquiv m v k).1 := by
  rw [← ofFn_rightDiagBinEquiv m v, List.sum_ofFn]

/-- Subset of binary inputs `v : Fin m → Fin 2` whose right-diagonal sum is at most `m / 2`. -/
def lowRightDiagFinset (m : ℕ) : Finset (Fin m → Fin 2) :=
  Finset.univ.filter (fun v : Fin m → Fin 2 =>
    ∑ k : Fin m, (rightDiagBinEquiv m v k).1 ≤ m / 2)

/-- **Complement Half-Space Lower Bound**: for every `m : ℕ`, at least half of all `2^m` binary
vectors `v : Fin m → Fin 2` have Gilbreath right-diagonal sum at most `m / 2`:
`2 ^ m ≤ 2 * (lowRightDiagFinset m).card`. -/
theorem card_lowRightDiagFinset_mul_2_ge (m : ℕ) :
    2 ^ m ≤ 2 * (lowRightDiagFinset m).card := by
  let flipVec : (Fin m → Fin 2) → (Fin m → Fin 2) := fun v =>
    (rightDiagBinEquiv m).symm (fun k => ⟨1 - (rightDiagBinEquiv m v k).1, by
      have := (rightDiagBinEquiv m v k).2; omega⟩)
  have hcover : (Finset.univ : Finset (Fin m → Fin 2)) ⊆
      lowRightDiagFinset m ∪ (lowRightDiagFinset m).image flipVec := by
    intro v _
    rw [Finset.mem_union]
    by_cases hv : ∑ k : Fin m, (rightDiagBinEquiv m v k).1 ≤ m / 2
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)
    · refine Or.inr (Finset.mem_image.mpr ⟨flipVec v, ?_, ?_⟩)
      · rw [lowRightDiagFinset, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have happ : rightDiagBinEquiv m (flipVec v) =
            (fun k : Fin m => (⟨1 - (rightDiagBinEquiv m v k).1, by
              have := (rightDiagBinEquiv m v k).2; omega⟩ : Fin 2)) :=
          (rightDiagBinEquiv m).apply_symm_apply _
        rw [happ]
        have hsum_comp :
            (∑ k : Fin m, (1 - (rightDiagBinEquiv m v k).1)) +
              (∑ k : Fin m, (rightDiagBinEquiv m v k).1) = m := by
          rw [← Finset.sum_add_distrib]
          have h1 : ∀ k : Fin m,
              (1 - (rightDiagBinEquiv m v k).1) + (rightDiagBinEquiv m v k).1 = 1 := by
            intro k; have := (rightDiagBinEquiv m v k).2; omega
          simp [h1]
        set sv := ∑ k : Fin m, (rightDiagBinEquiv m v k).1
        set sf := ∑ k : Fin m, (1 - (rightDiagBinEquiv m v k).1)
        omega
      · apply (rightDiagBinEquiv m).injective
        have h1 : rightDiagBinEquiv m (flipVec (flipVec v)) =
            (fun k : Fin m => (⟨1 - (rightDiagBinEquiv m (flipVec v) k).1, by
              have := (rightDiagBinEquiv m (flipVec v) k).2; omega⟩ : Fin 2)) :=
          (rightDiagBinEquiv m).apply_symm_apply _
        have h2 : rightDiagBinEquiv m (flipVec v) =
            (fun k : Fin m => (⟨1 - (rightDiagBinEquiv m v k).1, by
              have := (rightDiagBinEquiv m v k).2; omega⟩ : Fin 2)) :=
          (rightDiagBinEquiv m).apply_symm_apply _
        rw [h1]
        funext k; ext
        have h2k : (rightDiagBinEquiv m (flipVec v) k).1 = 1 - (rightDiagBinEquiv m v k).1 :=
          congrArg Fin.val (congrFun h2 k)
        dsimp only
        rw [h2k]
        have := (rightDiagBinEquiv m v k).2; omega
  have hcard_univ : (Finset.univ : Finset (Fin m → Fin 2)).card = 2 ^ m := by simp
  calc
    2 ^ m = (Finset.univ : Finset (Fin m → Fin 2)).card := hcard_univ.symm
    _ ≤ (lowRightDiagFinset m ∪ (lowRightDiagFinset m).image flipVec).card :=
        Finset.card_le_card hcover
    _ ≤ (lowRightDiagFinset m).card + ((lowRightDiagFinset m).image flipVec).card :=
        Finset.card_union_le _ _
    _ ≤ (lowRightDiagFinset m).card + (lowRightDiagFinset m).card :=
        Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * (lowRightDiagFinset m).card := by omega

/-! ## 3. Fourth-power spike schedule and `(1/2 + o(1)) n` linear growth ceiling -/

/-- Linear growth ceiling `(1/2 + o(1)) n` (`⌊n/2⌋ + 2⌊√n⌋ + 3`). -/
def linearCeiling (n : ℕ) : ℕ :=
  n / 2 + 2 * Nat.sqrt n + 3

theorem linearCeiling_mono : Monotone linearCeiling := by
  intro a b hab
  dsimp [linearCeiling]
  have h1 : a / 2 ≤ b / 2 := Nat.div_le_div_right hab
  have h2 : Nat.sqrt a ≤ Nat.sqrt b := Nat.sqrt_le_sqrt hab
  omega

theorem linearCeiling_ge_3 (n : ℕ) : 3 ≤ linearCeiling n := by
  dsimp [linearCeiling]; omega

/-- For all `L ≥ 16`, `linearCeiling L ≤ 2 * L`. -/
theorem linearCeiling_le_2_mul {L : ℕ} (hL : 16 ≤ L) : linearCeiling L ≤ 2 * L := by
  have hsq4 : 4 ≤ Nat.sqrt L := by
    have h4 : 4 = Nat.sqrt (4 * 4) := (Nat.sqrt_eq 4).symm
    rw [h4]
    exact Nat.sqrt_le_sqrt hL
  have hprod : 4 * Nat.sqrt L ≤ L := by
    calc
      4 * Nat.sqrt L ≤ Nat.sqrt L * Nat.sqrt L := Nat.mul_le_mul_right _ hsq4
      _ ≤ L := Nat.sqrt_le L
  dsimp [linearCeiling]
  omega

/-- Fourth-power block length schedule `spikeLen 0 = 16`, `spikeLen (r + 1) = (spikeLen r) ^ 4`. -/
def spikeLen : ℕ → ℕ
  | 0 => 16
  | r + 1 => (spikeLen r) ^ 4

theorem spikeLen_ge_16 (r : ℕ) : 16 ≤ spikeLen r := by
  induction r with
  | zero => decide
  | succ r ih =>
    dsimp [spikeLen]
    calc
      16 ≤ 16 ^ 4 := by decide
      _ ≤ (spikeLen r) ^ 4 := Nat.pow_le_pow_left ih 4

theorem spikeLen_lt_succ (r : ℕ) : spikeLen r + 2 ≤ spikeLen (r + 1) := by
  have h16 := spikeLen_ge_16 r
  dsimp [spikeLen]
  have hcube : 16 ≤ spikeLen r * spikeLen r * spikeLen r := by
    calc
      16 ≤ 16 * 16 * 16 := by decide
      _ ≤ spikeLen r * spikeLen r * spikeLen r :=
        Nat.mul_le_mul (Nat.mul_le_mul h16 h16) h16
  have hpow : spikeLen r * 16 ≤ (spikeLen r) ^ 4 := by
    have heq : spikeLen r * (spikeLen r * spikeLen r * spikeLen r) = (spikeLen r) ^ 4 := by ring
    rw [← heq]
    exact Nat.mul_le_mul_left (spikeLen r) hcube
  omega

theorem spikeLen_strictMono : StrictMono spikeLen := by
  refine strictMono_nat_of_lt_succ (fun r => ?_)
  have := spikeLen_lt_succ r
  omega

theorem spikeLen_ge_id (r : ℕ) : r + 16 ≤ spikeLen r := by
  induction r with
  | zero => decide
  | succ r ih =>
    have := spikeLen_lt_succ r
    omega

theorem sqrt_spikeLen_succ (r : ℕ) :
    Nat.sqrt (spikeLen (r + 1)) = (spikeLen r) ^ 2 := by
  have hsq : spikeLen (r + 1) = ((spikeLen r) ^ 2) * ((spikeLen r) ^ 2) := by
    dsimp [spikeLen]; ring
  rw [hsq, Nat.sqrt_eq]

/-- Predicate identifying the sparse spike coordinates `i = spikeLen (r + 1) - 1` (`r : ℕ`). -/
def IsSpikeCoord (i : ℕ) : Prop :=
  ∃ r : ℕ, i = spikeLen (r + 1) - 1

/-- Every coordinate strictly inside `(spikeLen r - 1, spikeLen (r + 1) - 1)` is a non-spike
coordinate. -/
theorem not_isSpikeCoord_of_mem_mid (r j : ℕ)
    (hj_lo : spikeLen r ≤ j) (hj_hi : j < spikeLen (r + 1) - 1) :
    ¬ IsSpikeCoord j := by
  rintro ⟨s, rfl⟩
  have hs16 := spikeLen_ge_16 (s + 1)
  have hr16 := spikeLen_ge_16 (r + 1)
  rcases lt_trichotomy (s + 1) (r + 1) with hlt | heq | hgt
  · have hle : spikeLen (s + 1) ≤ spikeLen r :=
      spikeLen_strictMono.monotone (Nat.le_of_lt_succ hlt)
    omega
  · rw [heq] at hj_hi
    omega
  · have hge : spikeLen (r + 2) ≤ spikeLen (s + 1) :=
      spikeLen_strictMono.monotone hgt
    have hstep : spikeLen (r + 1) + 2 ≤ spikeLen (r + 2) := spikeLen_lt_succ (r + 1)
    omega

/-! ## 4. Measure-theoretic probability space and almost-sure Gilbreath breakdown -/

/-- Maximal feasible anti-concentration range: no probability measure `ν` on `ℕ` can satisfy
`∀ A, Is2Separated A → (ν A).toReal ≤ 1 - ε` when `ε > 1/2`, because the even and odd natural
numbers partition `ℕ` into two `2`-separated sets. -/
theorem eps_of_2_separated_le_half (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {ε : ℝ} (hsep : ∀ A : Set ℕ, Is2Separated A → (ν A).toReal ≤ 1 - ε) :
    ε ≤ 1 / 2 := by
  let E : Set ℕ := {x : ℕ | x % 2 = 0}
  let O : Set ℕ := {x : ℕ | x % 2 = 1}
  have hE_sep : Is2Separated E := by
    intro x hx y hy hne; dsimp [E, absDiff] at *; omega
  have hO_sep : Is2Separated O := by
    intro x hx y hy hne; dsimp [O, absDiff] at *; omega
  have hunion : E ∪ O = Set.univ := by
    ext x; simp only [E, O, Set.mem_union, Set.mem_ofPred, Set.mem_univ, iff_true]; omega
  have hdisj : Disjoint E O := by
    rw [Set.disjoint_left]
    intro x hxE hxO
    change x % 2 = 0 at hxE
    change x % 2 = 1 at hxO
    omega
  have hsum : ν Set.univ = ν E + ν O := by
    rw [← hunion, measure_union hdisj (MeasurableSet.of_discrete)]
  have hone : (ν Set.univ).toReal = 1 := by simp [measure_univ]
  have hadd_real : (ν Set.univ).toReal = (ν E).toReal + (ν O).toReal := by
    rw [hsum, ENNReal.toReal_add (measure_ne_top ν E) (measure_ne_top ν O)]
  have hE := hsep E hE_sep
  have hO := hsep O hO_sep
  linarith

/-- Coordinate value decoder `Fin 3 → ℕ` at index `i`:
- on non-spike coordinates, `0 ↦ 0, 1 ↦ 1, 2 ↦ 0` (always `≤ 1`);
- on spike coordinates, `0 ↦ 0, 1 ↦ 1, 2 ↦ linearCeiling (i + 1)`. -/
noncomputable def spikeValMap (i : ℕ) (z : Fin 3) : ℕ :=
  open scoped Classical in
  if IsSpikeCoord i then
    if z.1 = 0 then 0 else if z.1 = 1 then 1 else linearCeiling (i + 1)
  else
    if z.1 = 1 then 1 else 0

theorem spikeValMap_le_linearCeiling (i : ℕ) (z : Fin 3) :
    spikeValMap i z ≤ linearCeiling (i + 1) := by
  classical
  dsimp [spikeValMap]
  have h3 := linearCeiling_ge_3 (i + 1)
  split_ifs <;> omega

theorem spikeValMap_nonSpike_le_one {i : ℕ} (hns : ¬ IsSpikeCoord i) (z : Fin 3) :
    spikeValMap i z ≤ 1 := by
  classical
  dsimp [spikeValMap]
  split_ifs <;> omega

theorem spikeValMap_nonSpike_bit {i : ℕ} (hns : ¬ IsSpikeCoord i) (b : Fin 2) :
    spikeValMap i ⟨b.1, by omega⟩ = b.1 := by
  classical
  dsimp [spikeValMap]
  have hb := b.2
  split_ifs <;> omega

theorem spikeValMap_spike_2 {i : ℕ} (hs : IsSpikeCoord i) :
    spikeValMap i 2 = linearCeiling (i + 1) := by
  classical
  dsimp [spikeValMap]
  simp only [hs, ↓reduceIte]

/-- Non-spike coordinate weights `(1/2, 1/2, 0)` on `Fin 3`. -/
noncomputable def nonSpikeWeights : Fin 3 → ℝ≥0∞
  | ⟨0, _⟩ => ENNReal.ofReal (1 / 2)
  | ⟨1, _⟩ => ENNReal.ofReal (1 / 2)
  | ⟨_ + 2, _⟩ => 0

theorem sum_nonSpikeWeights : ∑ z : Fin 3, nonSpikeWeights z = 1 := by
  rw [Fin.sum_univ_three]
  dsimp [nonSpikeWeights]
  rw [add_zero, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

theorem nonSpikeWeights_of_fin2 (b : Fin 2) (h : b.1 < 3) :
    nonSpikeWeights ⟨b.1, h⟩ = ENNReal.ofReal (1 / 2) := by
  rcases b with ⟨bv, hbv⟩
  interval_cases bv <;> rfl

/-- Spike coordinate weights `(ε, ε, 1 - 2ε)` on `Fin 3` for `0 < ε < 1/2`. -/
noncomputable def spikeWeights (ε : ℝ) : Fin 3 → ℝ≥0∞
  | ⟨0, _⟩ => ENNReal.ofReal ε
  | ⟨1, _⟩ => ENNReal.ofReal ε
  | ⟨_ + 2, _⟩ => ENNReal.ofReal (1 - 2 * ε)

theorem sum_spikeWeights {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / 2) :
    ∑ z : Fin 3, spikeWeights ε z = 1 := by
  rw [Fin.sum_univ_three]
  dsimp [spikeWeights]
  rw [← ENNReal.ofReal_add (le_of_lt hε_pos) (le_of_lt hε_pos),
      ← ENNReal.ofReal_add (by linarith) (by linarith)]
  have h1 : ε + ε + (1 - 2 * ε) = 1 := by ring
  rw [h1, ENNReal.ofReal_one]

/-- Coordinate `PMF (Fin 3)` at index `i`. -/
noncomputable def gilbreathCoordPMF {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / 2) (i : ℕ) :
    PMF (Fin 3) :=
  open scoped Classical in
  if IsSpikeCoord i then
    PMF.ofFintype (spikeWeights ε) (sum_spikeWeights hε_pos hε_lt)
  else
    PMF.ofFintype nonSpikeWeights sum_nonSpikeWeights

/-- Product probability measure `μ = Measure.infinitePi ...` on `ℕ → Fin 3`. -/
noncomputable def gilbreathLinearMeasure {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / 2) :
    Measure (ℕ → Fin 3) :=
  Measure.infinitePi (fun i => (gilbreathCoordPMF hε_pos hε_lt i).toMeasure)

/-- Single-coordinate marginal `2`-separated bound `(P_i {z | spikeValMap i z ∈ A}) ≤ ofReal (1 - ε)`. -/
private theorem coordPMF_2Separated_le {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / 2)
    (i : ℕ) {A : Set ℕ} (hA : Is2Separated A) :
    (gilbreathCoordPMF hε_pos hε_lt i).toMeasure {z : Fin 3 | spikeValMap i z ∈ A} ≤
      ENNReal.ofReal (1 - ε) := by
  classical
  rw [PMF.toMeasure_apply_fintype, Fin.sum_univ_three]
  have hnot_both : ¬ (0 ∈ A ∧ 1 ∈ A) := by
    rintro ⟨h0, h1⟩
    have hsep := hA 0 h0 1 h1 (by omega)
    dsimp [absDiff] at hsep; omega
  by_cases hs : IsSpikeCoord i
  · have hpmf : ∀ z : Fin 3, gilbreathCoordPMF hε_pos hε_lt i z = spikeWeights ε z := by
      intro z; simp [gilbreathCoordPMF, hs]
    have hv0 : spikeValMap i 0 = 0 := by simp [spikeValMap, hs]
    have hv1 : spikeValMap i 1 = 1 := by simp [spikeValMap, hs]
    simp only [Set.indicator_apply, Set.mem_ofPred, hpmf, hv0, hv1]
    dsimp [spikeWeights]
    by_cases h0 : (0 : ℕ) ∈ A
    · have h1 : (1 : ℕ) ∉ A := fun h => hnot_both ⟨h0, h⟩
      simp only [h0, h1, ↓reduceIte, add_zero]
      by_cases h2 : spikeValMap i 2 ∈ A
      · simp only [h2, ↓reduceIte]
        rw [← ENNReal.ofReal_add (le_of_lt hε_pos) (by linarith)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      · simp only [h2, ↓reduceIte, add_zero]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    · simp only [h0, ↓reduceIte, zero_add]
      by_cases h1 : (1 : ℕ) ∈ A
      · simp only [h1, ↓reduceIte]
        by_cases h2 : spikeValMap i 2 ∈ A
        · simp only [h2, ↓reduceIte]
          rw [← ENNReal.ofReal_add (le_of_lt hε_pos) (by linarith)]
          exact ENNReal.ofReal_le_ofReal (by linarith)
        · simp only [h2, ↓reduceIte, add_zero]
          exact ENNReal.ofReal_le_ofReal (by linarith)
      · simp only [h1, ↓reduceIte, zero_add]
        by_cases h2 : spikeValMap i 2 ∈ A
        · simp only [h2, ↓reduceIte]
          exact ENNReal.ofReal_le_ofReal (by linarith)
        · simp only [h2, ↓reduceIte]
          exact bot_le
  · have hpmf : ∀ z : Fin 3, gilbreathCoordPMF hε_pos hε_lt i z = nonSpikeWeights z := by
      intro z; simp [gilbreathCoordPMF, hs]
    have hv0 : spikeValMap i 0 = 0 := by simp [spikeValMap, hs]
    have hv1 : spikeValMap i 1 = 1 := by simp [spikeValMap, hs]
    simp only [Set.indicator_apply, Set.mem_ofPred, hpmf, hv0, hv1]
    dsimp [nonSpikeWeights]
    simp only [ite_self, add_zero]
    by_cases h0 : (0 : ℕ) ∈ A
    · have h1 : (1 : ℕ) ∉ A := fun h => hnot_both ⟨h0, h⟩
      simp only [h0, h1, ↓reduceIte, add_zero]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · simp only [h0, ↓reduceIte, zero_add]
      split_ifs
      · exact ENNReal.ofReal_le_ofReal (by linarith)
      · exact bot_le

/-- Length of the pure-binary interior `[spikeLen r, spikeLen (r + 1) - 2]` of block `r`. -/
def midBlockLen (r : ℕ) : ℕ :=
  spikeLen (r + 1) - 1 - spikeLen r

/-- Disjoint block index interval `J_r = [spikeLen r, spikeLen (r + 1) - 1]`. -/
def blockFinset (r : ℕ) : Finset ℕ :=
  Finset.Icc (spikeLen r) (spikeLen (r + 1) - 1)

theorem blockFinset_pairwiseDisjoint :
    (Set.univ : Set ℕ).PairwiseDisjoint blockFinset := by
  intro r₁ _ r₂ _ hne
  change Disjoint (blockFinset r₁) (blockFinset r₂)
  rw [Finset.disjoint_left]
  intro j hj1 hj2
  rw [blockFinset, Finset.mem_Icc] at hj1 hj2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : spikeLen (r₁ + 1) ≤ spikeLen r₂ := spikeLen_strictMono.monotone hlt
    have := spikeLen_lt_succ r₁
    omega
  · have hle : spikeLen (r₂ + 1) ≤ spikeLen r₁ := spikeLen_strictMono.monotone hgt
    have := spikeLen_lt_succ r₂
    omega

/-- Singleton target set at coordinate `j ∈ blockFinset r` prescribed by `v : Fin (midBlockLen r) → Fin 2`
on `[spikeLen r, spikeLen (r + 1) - 2]` and the spike value `2 : Fin 3` at `spikeLen (r + 1) - 1`. -/
def blockTarget (r : ℕ) (v : Fin (midBlockLen r) → Fin 2) (j : ℕ) : Set (Fin 3) :=
  if hj : spikeLen r ≤ j ∧ j < spikeLen r + midBlockLen r then
    {⟨(v ⟨j - spikeLen r, by omega⟩).1, by have := (v ⟨j - spikeLen r, by omega⟩).2; omega⟩}
  else
    {2}

theorem blockTarget_of_mid (r : ℕ) (v : Fin (midBlockLen r) → Fin 2) {j : ℕ}
    (h1 : spikeLen r ≤ j) (h2 : j < spikeLen r + midBlockLen r) :
    blockTarget r v j =
      {⟨(v ⟨j - spikeLen r, by omega⟩).1,
        by have := (v ⟨j - spikeLen r, by omega⟩).2; omega⟩} := by
  unfold blockTarget
  split_ifs with h
  · rfl
  · exact absurd ⟨h1, h2⟩ h

/-- Cylinder set on `blockFinset r` associated with `v : Fin (midBlockLen r) → Fin 2`. -/
def blockCylinder (r : ℕ) (v : Fin (midBlockLen r) → Fin 2) : Set (ℕ → Fin 3) :=
  (blockFinset r : Set ℕ).pi (blockTarget r v)

theorem measurableSet_blockCylinder (r : ℕ) (v : Fin (midBlockLen r) → Fin 2) :
    MeasurableSet (blockCylinder r v) :=
  MeasurableSet.pi (Finset.countable_toSet _) (fun _ _ => MeasurableSet.of_discrete)

theorem blockCylinder_disjoint (r : ℕ) {v₁ v₂ : Fin (midBlockLen r) → Fin 2} (hne : v₁ ≠ v₂) :
    Disjoint (blockCylinder r v₁) (blockCylinder r v₂) := by
  rw [Set.disjoint_left]
  intro ω h1 h2
  apply hne
  funext k
  have hj_mem : spikeLen r + k.1 ∈ blockFinset r := by
    rw [blockFinset, Finset.mem_Icc]
    have hk := k.2
    have hstep := spikeLen_lt_succ r
    dsimp [midBlockLen] at hk
    omega
  have hm1 := h1 (spikeLen r + k.1) hj_mem
  have hm2 := h2 (spikeLen r + k.1) hj_mem
  rw [blockTarget_of_mid r v₁ (by omega) (by omega), Set.mem_singleton_iff] at hm1
  rw [blockTarget_of_mid r v₂ (by omega) (by omega), Set.mem_singleton_iff] at hm2
  have hsub : spikeLen r + k.1 - spikeLen r = k.1 := by omega
  ext
  have heq : (v₁ ⟨spikeLen r + k.1 - spikeLen r, by omega⟩).1 =
      (v₂ ⟨spikeLen r + k.1 - spikeLen r, by omega⟩).1 :=
    congrArg (Fin.val : Fin 3 → ℕ) (hm1.symm.trans hm2)
  simpa [hsub] using heq

/-- Block-`r` spike-breakthrough event: union of `blockCylinder r v` over `v ∈ lowRightDiagFinset (midBlockLen r)`. -/
def blockBreakEvent (r : ℕ) : Set (ℕ → Fin 3) :=
  ⋃ v ∈ lowRightDiagFinset (midBlockLen r), blockCylinder r v

theorem measurableSet_blockBreakEvent (r : ℕ) : MeasurableSet (blockBreakEvent r) :=
  Finset.measurableSet_biUnion _ (fun v _ => measurableSet_blockCylinder r v)

/-- Every `ω ∈ blockBreakEvent r` forces `3 ≤ gilbreathEntry (fun k => spikeValMap k (ω k)) (spikeLen (r + 1) - 1) 0`. -/
theorem gilbreathEntry_ge_3_of_mem_blockBreakEvent {r : ℕ} {ω : ℕ → Fin 3}
    (hω : ω ∈ blockBreakEvent r) :
    3 ≤ gilbreathEntry (fun k => spikeValMap k (ω k)) (spikeLen (r + 1) - 1) 0 := by
  simp only [blockBreakEvent, Set.mem_iUnion] at hω
  obtain ⟨v, hv_mem, hcyl⟩ := hω
  let a : ℕ → ℕ := fun k => spikeValMap k (ω k)
  let L := spikeLen r
  let m := midBlockLen r
  let N := spikeLen (r + 1)
  have hstep := spikeLen_lt_succ r
  have hLm : L + m = N - 1 := by dsimp [L, m, N, midBlockLen]; omega
  -- 1. Value at the spike coordinate `N - 1` is `linearCeiling N`.
  have hspike_mem : N - 1 ∈ blockFinset r := by
    rw [blockFinset, Finset.mem_Icc]; dsimp [N]; omega
  have hω_spike : ω (N - 1) = 2 := by
    have hm := hcyl (N - 1) hspike_mem
    have hnot : ¬ (spikeLen r ≤ N - 1 ∧ N - 1 < spikeLen r + midBlockLen r) := by
      dsimp [N, midBlockLen]; omega
    dsimp [blockTarget] at hm
    simpa [hnot] using hm
  have ha_spike : a (N - 1) = linearCeiling N := by
    dsimp [a]
    rw [hω_spike, spikeValMap_spike_2 ⟨r, rfl⟩]
    have hN1 : N - 1 + 1 = N := by dsimp [N]; omega
    rw [hN1]
  -- 2. Prefix bound `a j ≤ linearCeiling L` for all `j < L + m`.
  have hpref_bound : ∀ j < L + m, a j ≤ linearCeiling L := by
    intro j hj
    rcases lt_or_ge j L with hjL | hj_ge
    · exact le_trans (spikeValMap_le_linearCeiling j (ω j)) (linearCeiling_mono (by omega))
    · have hns : ¬ IsSpikeCoord j :=
        not_isSpikeCoord_of_mem_mid r j hj_ge (by dsimp [L, m, midBlockLen] at hj; omega)
      have h1 := spikeValMap_nonSpike_le_one hns (ω j)
      have h3 := linearCeiling_ge_3 L
      dsimp [a]
      omega
  -- 3. Interior right diagonal `(fun j => a (L + j))` agrees on `j < m` with `extendBinVec v`.
  have hmid_diag :
      rightDiag (fun j => a (L + j)) m = rightDiag (extendBinVec v) m := by
    refine rightDiag_congr (fun j hj => ?_)
    have hj_mem : L + j ∈ blockFinset r := by
      rw [blockFinset, Finset.mem_Icc]; dsimp [L, m, midBlockLen] at hj ⊢; omega
    have hm := hcyl (L + j) hj_mem
    rw [blockTarget_of_mid r v (by dsimp [L]; omega) (by dsimp [L, m]; omega),
      Set.mem_singleton_iff] at hm
    have hns : ¬ IsSpikeCoord (L + j) :=
      not_isSpikeCoord_of_mem_mid r (L + j) (by dsimp [L]; omega)
        (by dsimp [L, m, midBlockLen] at hj; omega)
    dsimp [a]
    rw [hm, spikeValMap_nonSpike_bit hns, extendBinVec, dite_eq_left_of_eq_true (eq_true hj)]
    have hsub : L + j - spikeLen r = j := by dsimp [L]; omega
    congr 2; ext; exact hsub
  have hv_sum : ∑ k : Fin m, (rightDiagBinEquiv m v k).1 ≤ m / 2 :=
    (Finset.mem_filter.mp hv_mem).2
  have hmid_sum : (rightDiag (fun j => a (L + j)) m).sum ≤ m / 2 := by
    rw [hmid_diag, rightDiag_extendBinVec_sum]
    exact hv_sum
  -- 4. Combine top/bottom sum bound with `linearCeiling L ≤ 2 * L` and `sqrt N = L ^ 2`.
  have hL16 : 16 ≤ L := spikeLen_ge_16 r
  have hLC : linearCeiling L ≤ 2 * L := linearCeiling_le_2_mul hL16
  have hLB : L * linearCeiling L ≤ 2 * Nat.sqrt N := by
    rw [show N = spikeLen (r + 1) from rfl, sqrt_spikeLen_succ r]
    calc
      L * linearCeiling L ≤ L * (2 * L) := Nat.mul_le_mul_left L hLC
      _ = 2 * L ^ 2 := by ring
  have hdiag_tot : (rightDiag a (N - 1)).sum ≤ N / 2 + 2 * Nat.sqrt N := by
    rw [← hLm]
    have hsplit := rightDiag_add_sum_le a L m (linearCeiling L) hpref_bound
    have hm_half : m / 2 ≤ N / 2 := Nat.div_le_div_right (by omega)
    omega
  -- 5. Conclude `3 ≤ gilbreathEntry a (N - 1) 0` via `term_le_gilbreathEntry_add_rightDiag_sum`.
  have hdom := term_le_gilbreathEntry_add_rightDiag_sum a (N - 1)
  rw [ha_spike] at hdom
  dsimp [linearCeiling] at hdom
  change 3 ≤ gilbreathEntry a (N - 1) 0
  omega

/-- Exact measure of a single cylinder `blockCylinder r v`:
`μ (blockCylinder r v) = ofReal (1 - 2 * ε) * (ofReal (1 / 2)) ^ (midBlockLen r)`. -/
private theorem measure_blockCylinder {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / 2)
    (r : ℕ) (v : Fin (midBlockLen r) → Fin 2) :
    gilbreathLinearMeasure hε_pos hε_lt (blockCylinder r v) =
      ENNReal.ofReal (1 - 2 * ε) * (ENNReal.ofReal (1 / 2)) ^ (midBlockLen r) := by
  classical
  dsimp [gilbreathLinearMeasure, blockCylinder]
  rw [Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete)]
  have hstep := spikeLen_lt_succ r
  have hsplit_J :
      blockFinset r =
        insert (spikeLen (r + 1) - 1)
          (Finset.Icc (spikeLen r) (spikeLen r + midBlockLen r - 1)) := by
    ext j
    simp only [blockFinset, Finset.mem_Icc, Finset.mem_insert]
    dsimp [midBlockLen]
    omega
  have hnot_J :
      spikeLen (r + 1) - 1 ∉ Finset.Icc (spikeLen r) (spikeLen r + midBlockLen r - 1) := by
    rw [Finset.mem_Icc]; dsimp [midBlockLen]; omega
  rw [hsplit_J, Finset.prod_insert hnot_J]
  have hspike_term :
      (gilbreathCoordPMF hε_pos hε_lt (spikeLen (r + 1) - 1)).toMeasure
          (blockTarget r v (spikeLen (r + 1) - 1)) =
        ENNReal.ofReal (1 - 2 * ε) := by
    have hnot_cond :
        ¬ (spikeLen r ≤ spikeLen (r + 1) - 1 ∧
            spikeLen (r + 1) - 1 < spikeLen r + midBlockLen r) := by
      dsimp [midBlockLen]; omega
    have hhs : IsSpikeCoord (spikeLen (r + 1) - 1) := ⟨r, rfl⟩
    dsimp [blockTarget]
    simp only [hnot_cond, ↓reduceDIte]
    rw [PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete]
    simp [gilbreathCoordPMF, hhs, spikeWeights]
  have hmid_prod :
      ∏ j ∈ Finset.Icc (spikeLen r) (spikeLen r + midBlockLen r - 1),
          (gilbreathCoordPMF hε_pos hε_lt j).toMeasure (blockTarget r v j) =
        (ENNReal.ofReal (1 / 2)) ^ (midBlockLen r) := by
    have hterm : ∀ j ∈ Finset.Icc (spikeLen r) (spikeLen r + midBlockLen r - 1),
        (gilbreathCoordPMF hε_pos hε_lt j).toMeasure (blockTarget r v j) =
          ENNReal.ofReal (1 / 2) := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hm_pos : 1 ≤ midBlockLen r := by dsimp [midBlockLen]; omega
      have hns : ¬ IsSpikeCoord j :=
        not_isSpikeCoord_of_mem_mid r j hj.1 (by dsimp [midBlockLen] at hj; omega)
      rw [blockTarget_of_mid r v hj.1 (by omega),
        PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete]
      simp only [gilbreathCoordPMF, hns, ↓reduceIte, PMF.ofFintype_apply]
      exact nonSpikeWeights_of_fin2 (v ⟨j - spikeLen r, by omega⟩) _
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, Nat.card_Icc]
    have hcard : spikeLen r + midBlockLen r - 1 + 1 - spikeLen r = midBlockLen r := by
      dsimp [midBlockLen]; omega
    rw [hcard]
  rw [hspike_term, hmid_prod]

/-- Uniform positive lower bound `ofReal ((1 - 2 * ε) / 2) ≤ μ (blockBreakEvent r)` for all `r : ℕ`. -/
private theorem measure_blockBreakEvent_ge {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / 2) (r : ℕ) :
    ENNReal.ofReal ((1 - 2 * ε) / 2) ≤
      gilbreathLinearMeasure hε_pos hε_lt (blockBreakEvent r) := by
  have hdisj : (lowRightDiagFinset (midBlockLen r) : Set (Fin (midBlockLen r) → Fin 2)).PairwiseDisjoint
      (blockCylinder r) :=
    fun v₁ _ v₂ _ hne => blockCylinder_disjoint r hne
  dsimp [blockBreakEvent]
  rw [measure_biUnion_finset hdisj (fun v _ => measurableSet_blockCylinder r v)]
  simp_rw [measure_blockCylinder hε_pos hε_lt r]
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard := card_lowRightDiagFinset_mul_2_ge (midBlockLen r)
  have hcard_real : ((2 : ℝ) ^ (midBlockLen r)) / 2 ≤
      ((lowRightDiagFinset (midBlockLen r)).card : ℝ) := by
    have hnat : (2 ^ (midBlockLen r) : ℝ) ≤
        2 * ((lowRightDiagFinset (midBlockLen r)).card : ℝ) := by
      exact_mod_cast hcard
    linarith
  have hrew :
      ((lowRightDiagFinset (midBlockLen r)).card : ℝ≥0∞) *
          (ENNReal.ofReal (1 - 2 * ε) * (ENNReal.ofReal (1 / 2)) ^ (midBlockLen r)) =
        ENNReal.ofReal
          (((lowRightDiagFinset (midBlockLen r)).card : ℝ) *
            ((1 - 2 * ε) * (1 / 2 : ℝ) ^ (midBlockLen r))) := by
    rw [← ENNReal.ofReal_pow (by norm_num),
        ← ENNReal.ofReal_mul (by linarith),
        ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  rw [hrew]
  refine ENNReal.ofReal_le_ofReal ?_
  have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (midBlockLen r) := by positivity
  have hprod_id : ((2 : ℝ) ^ (midBlockLen r) / 2) * ((1 - 2 * ε) * (1 / 2 : ℝ) ^ (midBlockLen r)) =
      (1 - 2 * ε) / 2 := by
    have hmul : (2 : ℝ) ^ (midBlockLen r) * (1 / 2 : ℝ) ^ (midBlockLen r) = 1 := by
      rw [← mul_pow]; norm_num
    calc
      ((2 : ℝ) ^ (midBlockLen r) / 2) * ((1 - 2 * ε) * (1 / 2 : ℝ) ^ (midBlockLen r))
        = ((1 - 2 * ε) / 2) * ((2 : ℝ) ^ (midBlockLen r) * (1 / 2 : ℝ) ^ (midBlockLen r)) := by ring
      _ = (1 - 2 * ε) / 2 := by rw [hmul, mul_one]
  rw [← hprod_id]
  refine mul_le_mul_of_nonneg_right hcard_real ?_
  exact mul_nonneg (by linarith) (le_of_lt hpow_pos)

/-- Mutual independence `iIndepSet blockBreakEvent μ` across all blocks `r : ℕ`. -/
private theorem iIndepSet_blockBreakEvent {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / 2) :
    ProbabilityTheory.iIndepSet blockBreakEvent (gilbreathLinearMeasure hε_pos hε_lt) := by
  classical
  rw [ProbabilityTheory.iIndepSet_iff_meas_biInter (fun r => measurableSet_blockBreakEvent r)]
  intro s
  let μ := gilbreathLinearMeasure hε_pos hε_lt
  let S_v : (r : s) → Finset (Fin (midBlockLen r.1) → Fin 2) :=
    fun r => lowRightDiagFinset (midBlockLen r.1)
  let PiSet := Fintype.piFinset S_v
  let mergedTarget (x : (r : s) → Fin (midBlockLen r.1) → Fin 2) (j : ℕ) : Set (Fin 3) :=
    if hex : ∃ r : s, j ∈ blockFinset r.1 then
      blockTarget (Classical.choose hex).1 (x (Classical.choose hex)) j
    else
      Set.univ
  let mergedCyl (x : (r : s) → Fin (midBlockLen r.1) → Fin 2) : Set (ℕ → Fin 3) :=
    ((s.biUnion blockFinset : Finset ℕ) : Set ℕ).pi (mergedTarget x)
  have hchoose_eq : ∀ (r : s) {j : ℕ} (hj : j ∈ blockFinset r.1),
      have hex : ∃ r' : s, j ∈ blockFinset r'.1 := ⟨r, hj⟩
      Classical.choose hex = r := by
    intro r j hj
    have hex : ∃ r' : s, j ∈ blockFinset r'.1 := ⟨r, hj⟩
    let r' := Classical.choose hex
    have hj' : j ∈ blockFinset r'.1 := Classical.choose_spec hex
    by_contra hne
    have hne_val : r'.1 ≠ r.1 := fun h => hne (Subtype.ext h)
    have hdisj := blockFinset_pairwiseDisjoint (Set.mem_univ r'.1) (Set.mem_univ r.1) hne_val
    exact Finset.disjoint_left.mp hdisj hj' hj
  have hmt_eq : ∀ (x : (r : s) → Fin (midBlockLen r.1) → Fin 2) (r : s) {j : ℕ}
      (hj : j ∈ blockFinset r.1),
      mergedTarget x j = blockTarget r.1 (x r) j := by
    intro x r j hj
    dsimp [mergedTarget]
    split_ifs with hex
    · have hce : Classical.choose hex = r := hchoose_eq r hj
      rw [hce]
    · exact absurd ⟨r, hj⟩ hex
  have hinter_eq :
      (⋂ r ∈ s, blockBreakEvent r) = ⋃ x ∈ PiSet, mergedCyl x := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_iUnion, blockBreakEvent]
    constructor
    · intro h
      have hchoice : ∀ r : s, ∃ v, ∃ (_ : v ∈ S_v r), ω ∈ blockCylinder r.1 v :=
        fun r => h r.1 r.2
      let x : (r : s) → Fin (midBlockLen r.1) → Fin 2 := fun r => Classical.choose (hchoice r)
      refine ⟨x, Fintype.mem_piFinset.mpr (fun r => Classical.choose (Classical.choose_spec (hchoice r))), ?_⟩
      intro j hj
      rw [Finset.mem_coe, Finset.mem_biUnion] at hj
      obtain ⟨r₀, hr₀s, hj_r₀⟩ := hj
      let r : s := ⟨r₀, hr₀s⟩
      rw [hmt_eq x r hj_r₀]
      exact Classical.choose_spec (Classical.choose_spec (hchoice r)) j hj_r₀
    · rintro ⟨x, hx_mem, hω_cyl⟩ r₀ hr₀s
      let r : s := ⟨r₀, hr₀s⟩
      refine ⟨x r, (Fintype.mem_piFinset.mp hx_mem) r, ?_⟩
      intro j hj_r
      have hj_bi : j ∈ (s.biUnion blockFinset : Set ℕ) :=
        Finset.mem_biUnion.mpr ⟨r.1, r.2, hj_r⟩
      have hm := hω_cyl j hj_bi
      rwa [hmt_eq x r hj_r] at hm
  have hmerged_disj : (PiSet : Set ((r : s) → Fin (midBlockLen r.1) → Fin 2)).PairwiseDisjoint
      mergedCyl := by
    intro x₁ _ x₂ _ hne
    change Disjoint (mergedCyl x₁) (mergedCyl x₂)
    rw [Set.disjoint_left]
    intro ω h1 h2
    apply hne
    funext r
    by_contra hxr
    have hdisj := blockCylinder_disjoint r.1 hxr
    have hω1 : ω ∈ blockCylinder r.1 (x₁ r) := by
      intro j hj
      have hj_bi : j ∈ (s.biUnion blockFinset : Set ℕ) :=
        Finset.mem_biUnion.mpr ⟨r.1, r.2, hj⟩
      have hm := h1 j hj_bi
      rwa [hmt_eq x₁ r hj] at hm
    have hω2 : ω ∈ blockCylinder r.1 (x₂ r) := by
      intro j hj
      have hj_bi : j ∈ (s.biUnion blockFinset : Set ℕ) :=
        Finset.mem_biUnion.mpr ⟨r.1, r.2, hj⟩
      have hm := h2 j hj_bi
      rwa [hmt_eq x₂ r hj] at hm
    exact Set.disjoint_left.mp hdisj hω1 hω2
  have hmerged_meas : ∀ x ∈ PiSet, MeasurableSet (mergedCyl x) :=
    fun _ _ => MeasurableSet.pi (Finset.countable_toSet _) (fun _ _ => MeasurableSet.of_discrete)
  change μ (⋂ r ∈ s, blockBreakEvent r) = ∏ r ∈ s, μ (blockBreakEvent r)
  rw [hinter_eq, measure_biUnion_finset hmerged_disj hmerged_meas]
  have hmerged_eval : ∀ x : (r : s) → Fin (midBlockLen r.1) → Fin 2,
      μ (mergedCyl x) = ∏ r : s, μ (blockCylinder r.1 (x r)) := by
    intro x
    dsimp [μ, gilbreathLinearMeasure, mergedCyl]
    rw [Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete)]
    have hs_disj : (s : Set ℕ).PairwiseDisjoint blockFinset :=
      fun r₁ hr₁ r₂ hr₂ hne => blockFinset_pairwiseDisjoint (Set.mem_univ r₁) (Set.mem_univ r₂) hne
    rw [Finset.prod_biUnion hs_disj, ← Finset.prod_coe_sort s]
    refine Finset.prod_congr rfl (fun r _ => ?_)
    dsimp [blockCylinder]
    rw [Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete)]
    refine Finset.prod_congr rfl (fun j hj => ?_)
    rw [hmt_eq x r hj]
  simp_rw [hmerged_eval]
  rw [← Finset.prod_univ_sum S_v (fun r v => μ (blockCylinder r.1 v)), ← Finset.prod_coe_sort s]
  refine Finset.prod_congr rfl (fun r _ => ?_)
  dsimp [blockBreakEvent, S_v]
  exact (measure_biUnion_finset
    (fun v₁ _ v₂ _ hne => blockCylinder_disjoint r.1 hne)
    (fun v _ => measurableSet_blockCylinder r.1 v)).symm

/-- **Linear-Threshold Sharpness for Chase–Hunter–Tao Theorem 1.3**
(`arXiv:2607.08712v1`, §1.2, Remark 1.5, Remark 4.5):
For every `ε ∈ (0, 1/2)`, there exists a probability space `(Ω, μ)` (specifically
`Ω = ℕ → Fin 3` with `μ = gilbreathLinearMeasure`) and an independent sequence `X : ℕ → Ω → ℕ`
of non-negative integer random variables such that:
1. `X` is mutually independent (`ProbabilityTheory.iIndepFun X μ`);
2. For **all** `i : ℕ` and **all** `ω : Ω`,
   `X i ω ≤ (i + 1) / 2 + 2 * Nat.sqrt (i + 1) + 3` (`= (1/2 + o(1)) (i + 1)`);
3. For **all** `i : ℕ` and every `2`-separated set `A ⊆ ℕ`,
   `(μ {ω | X i ω ∈ A}).toReal ≤ 1 - ε`;
4. With probability `1`, the Gilbreath left diagonal `gilbreathEntry (fun k => X k ω) n 0` takes
   values `≥ 3` (hence `∉ {0, 1}`) for infinitely many `n : ℕ`. -/
theorem chase_hunter_tao_linear_threshold_sharpness {ε : ℝ}
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / 2) :
    let μ := gilbreathLinearMeasure hε_pos hε_lt
    let X : ℕ → (ℕ → Fin 3) → ℕ := fun i ω => spikeValMap i (ω i)
    IsProbabilityMeasure μ ∧
    ProbabilityTheory.iIndepFun X μ ∧
    (∀ (i : ℕ) (ω : ℕ → Fin 3), X i ω ≤ (i + 1) / 2 + 2 * Nat.sqrt (i + 1) + 3) ∧
    (∀ (i : ℕ) (A : Set ℕ), Is2Separated A → (μ {ω | X i ω ∈ A}).toReal ≤ 1 - ε) ∧
    μ {ω | ∀ N : ℕ, ∃ n ≥ N, 3 ≤ gilbreathEntry (fun k => X k ω) n 0} = 1 := by
  intro μ X
  have hprob_coord : ∀ i : ℕ, IsProbabilityMeasure (gilbreathCoordPMF hε_pos hε_lt i).toMeasure :=
    fun i => PMF.toMeasure.isProbabilityMeasure _
  have hprob : IsProbabilityMeasure μ := by
    dsimp [μ, gilbreathLinearMeasure]; infer_instance
  refine ⟨hprob, ?_, ?_, ?_, ?_⟩
  · -- 1. Mutual independence
    exact ProbabilityTheory.iIndepFun_infinitePi (fun i => Measurable.of_discrete)
  · -- 2. Pointwise `(1/2 + o(1)) (i + 1)` linear growth bound
    intro i ω
    exact spikeValMap_le_linearCeiling i (ω i)
  · -- 3. Uniform `2`-separated anti-concentration `≤ 1 - ε`
    intro i A hA
    have hcyl : {ω : ℕ → Fin 3 | X i ω ∈ A} =
        (({i} : Finset ℕ) : Set ℕ).pi (fun j => {z : Fin 3 | spikeValMap j z ∈ A}) := by
      ext ω; simp [X]
    have hmeas_le : μ {ω | X i ω ∈ A} ≤ ENNReal.ofReal (1 - ε) := by
      rw [hcyl]
      dsimp [μ, gilbreathLinearMeasure]
      rw [Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete), Finset.prod_singleton]
      exact coordPMF_2Separated_le hε_pos hε_lt i hA
    exact ENNReal.toReal_le_of_le_ofReal (by linarith) hmeas_le
  · -- 4. Almost-sure infinite Gilbreath breakdown via the Second Borel–Cantelli Lemma
    have hsum_top : ∑' r : ℕ, μ (blockBreakEvent r) = ⊤ := by
      let c₀ : ℝ := (1 - 2 * ε) / 2
      have hc₀_pos : 0 < c₀ := by dsimp [c₀]; linarith
      by_contra hne_top
      set T : ℝ := (∑' r : ℕ, μ (blockBreakEvent r)).toReal
      obtain ⟨M, hM⟩ := exists_nat_gt (T / c₀ + 1)
      have hle_tsum :
          ENNReal.ofReal ((M : ℝ) * c₀) ≤ ∑' r : ℕ, μ (blockBreakEvent r) := by
        calc
          ENNReal.ofReal ((M : ℝ) * c₀)
            = (M : ℝ≥0∞) * ENNReal.ofReal c₀ := by
                rw [ENNReal.ofReal_mul (Nat.cast_nonneg M), ENNReal.ofReal_natCast]
          _ = ∑ _r ∈ Finset.range M, ENNReal.ofReal c₀ := by
                simp
          _ ≤ ∑ r ∈ Finset.range M, μ (blockBreakEvent r) :=
                Finset.sum_le_sum (fun r _ => measure_blockBreakEvent_ge hε_pos hε_lt r)
          _ ≤ ∑' r : ℕ, μ (blockBreakEvent r) :=
                ENNReal.sum_le_tsum (Finset.range M)
      have hreal_le : (M : ℝ) * c₀ ≤ T :=
        (ENNReal.ofReal_le_iff_le_toReal hne_top).mp hle_tsum
      have hgt : T + c₀ < (M : ℝ) * c₀ := by
        have hdiv : (T / c₀ + 1) * c₀ = T + c₀ := by
          field_simp [ne_of_gt hc₀_pos]
        nlinarith [mul_lt_mul_of_pos_right hM hc₀_pos]
      linarith
    have hbc : μ (Filter.limsup blockBreakEvent Filter.atTop) = 1 :=
      ProbabilityTheory.measure_limsup_eq_one
        measurableSet_blockBreakEvent
        (iIndepSet_blockBreakEvent hε_pos hε_lt)
        hsum_top
    have hsub :
        Filter.limsup blockBreakEvent Filter.atTop ⊆
          {ω : ℕ → Fin 3 | ∀ N : ℕ, ∃ n ≥ N, 3 ≤ gilbreathEntry (fun k => X k ω) n 0} := by
      rw [Filter.limsup_eq_iInf_iSup_of_nat]
      intro ω hω N
      simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion] at hω
      obtain ⟨r, hrN, hω_r⟩ := hω N
      refine ⟨spikeLen (r + 1) - 1, ?_, gilbreathEntry_ge_3_of_mem_blockBreakEvent hω_r⟩
      have hge := spikeLen_ge_id (r + 1)
      omega
    have hle1 : μ {ω | ∀ N : ℕ, ∃ n ≥ N, 3 ≤ gilbreathEntry (fun k => X k ω) n 0} ≤ 1 := by
      have hm := measure_mono (μ := μ)
        (Set.subset_univ {ω | ∀ N : ℕ, ∃ n ≥ N, 3 ≤ gilbreathEntry (fun k => X k ω) n 0})
      rwa [measure_univ] at hm
    have hge1 : 1 ≤ μ {ω | ∀ N : ℕ, ∃ n ≥ N, 3 ≤ gilbreathEntry (fun k => X k ω) n 0} := by
      rw [← hbc]
      exact measure_mono hsub
    exact le_antisymm hle1 hge1

end TruthMines.Results.GilbreathConjecture
