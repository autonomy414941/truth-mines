import Mathlib.Data.Finset.Interval
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TruthMines.OpenlyDisjointCycles.Main

/-!
# Uncapped Transitive-Chain Two-Stage Regular Digraphs `D*(b, l)`

This module constructs and verifies in Lean 4 an infinite two-parameter family `D*(b, l)` of finite
nonempty regular simple digraphs with small cycle separators at every vertex, strictly improving
the asymptotic barrier `3 - √5 ≈ 0.7639320225` of the capped family `D(b, l)` from
`experiments/openly-disjoint-cycles/README.md` down to the quartic constant
`C* ≈ 0.7618195944 < 38091 / 50000 < 3 - √5` (and jumping the Lean-verified asymptotic bound in
`TruthMines.OpenlyDisjointCycles` from `7 / 9 ≈ 0.777778` past `3 - √5` to `C*`).

## Key structural improvement over `D(b, l)`

In the capped family `D(b, l)`, chain rule A1 truncated outgoing arcs of the first `b` chain
vertices `L(c, q, i)` (`i ≤ b`) at `j ≤ l - (b - i)` so that `L(c, q, i)` still sent all `k`
arcs to partner heads `K(c, q')`. That truncation wasted `b(b - 1) / 2` internal chain arcs per
side, inflating the joint budget to `2 b r = l(l + 1) + b(b - 1)` and locking the asymptotic
optimum at `min_y (y² - 2y + 5)/(y² + 1) = 3 - √5`.

In `D*(b, l)`, chain rule A1 is the **full transitive tournament** `i < j` on `Fin l`:
* Every chain vertex `j ∈ Fin l` receives `j` internal chain arcs and only `l - j` joint arcs from
  the opposite stage, reducing the degree equation to `2 b r = l(l + 1)` (`r = l(l + 1) / (2b)`).
* For `0 ≤ i < b` (0-indexed), `L(c, q, i)` sends `l - 1 - i` forward chain arcs, `b` joint arcs,
  `0` arcs to its own side's heads `K(c, q)`, and `k - (b - 1 - i)` arcs to partner heads `K(c, q')` by
  omitting `b - 1 - i` consecutive residues modulo `k`.
* Across `0 ≤ i < b`, partner chains omit `B = b(b - 1) / 2` consecutive residues modulo `k`,
  while across `b ≤ i < l`, own chains cover `A = (l - b)(l - b + 1) / 2` consecutive residues
  modulo `k`. Because `A = B + b k`, the fractional remainders of `A` and `B` modulo `k` cancel
  identically, giving every head vertex exact in-degree `(l + b) + (k - b) = r` while bounding
  each head's own-chain in-neighbourhood by `⌈A / k⌉ = (A + k - 1) / k`.
-/

set_option autoImplicit false

namespace TruthMines.OpenlyDisjointCycles

/-! ## Section 1: Parameters, Recursive Offsets, and Arithmetic Identities -/

/-- Recursive triangular sum `0 + 1 + 2 + ⋯ + m = m(m + 1) / 2`. -/
def triStep : ℕ → ℕ
  | 0 => 0
  | m + 1 => triStep m + (m + 1)

/-- Recursive strict lower triangular sum `0 + 0 + 1 + ⋯ + (m - 1) = m(m - 1) / 2`. -/
def omitStep : ℕ → ℕ
  | 0 => 0
  | m + 1 => omitStep m + m

/-- Recursive joint-arc offset `∑_{t < j} (l - t)` for 0-indexed chain vertex `j`. -/
def chainJointOffset (l : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => chainJointOffset l j + (l - j)

theorem two_mul_triStep (m : ℕ) : 2 * triStep m = m * (m + 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [triStep]
    linarith

theorem triStep_eq_div (m : ℕ) : triStep m = m * (m + 1) / 2 := by
  have h := two_mul_triStep m
  omega

theorem two_mul_omitStep (m : ℕ) : 2 * omitStep m = m * (m - 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ n =>
      simp only [omitStep, Nat.add_sub_cancel] at ih ⊢
      linarith

theorem omitStep_eq_div (m : ℕ) : omitStep m = m * (m - 1) / 2 := by
  have h := two_mul_omitStep m
  omega

theorem two_mul_chainJointOffset_aux (l : ℕ) :
    ∀ j : ℕ, j ≤ l → 2 * chainJointOffset l j + (l - j) * (l - j + 1) = l * (l + 1) := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [chainJointOffset]
  | succ j ih =>
    intro hj
    have hj' : j ≤ l := Nat.le_of_succ_le hj
    have hprev := ih hj'
    simp only [chainJointOffset]
    have hsub : l - j = (l - (j + 1)) + 1 := by omega
    rw [hsub] at hprev ⊢
    linarith

theorem two_mul_chainJointOffset_self (l : ℕ) :
    2 * chainJointOffset l l = l * (l + 1) := by
  have h := two_mul_chainJointOffset_aux l l (le_refl l)
  simp at h
  exact h

/-- Regularity degree `r = l(l + 1) / (2b)` of `D*(b, l)`. -/
def uncappedDegree (b l : ℕ) : ℕ :=
  l * (l + 1) / (2 * b)

/-- Number of head vertices per side `k = r - l` in `D*(b, l)`. -/
def uncappedHeads (b l : ℕ) : ℕ :=
  uncappedDegree b l - l

/-- Half the number of sides per stage `p = ⌈l / (2b)⌉` in `D*(b, l)`. -/
def uncappedHalfSides (b l : ℕ) : ℕ :=
  (l + 2 * b - 1) / (2 * b)

/-- Total joints per stage `G = 2 b p` in `D*(b, l)`. -/
def uncappedJoints (b l : ℕ) : ℕ :=
  2 * b * uncappedHalfSides b l

/-- Total own-chain-to-head arcs per side `A = (l - b)(l - b + 1) / 2`. -/
def uncappedOwnArcs (b l : ℕ) : ℕ :=
  triStep (l - b)

/-- Upper bound `⌈A / k⌉` on the number of own-chain vertices pointing to any single head. -/
def uncappedHeadOwnIn (b l : ℕ) : ℕ :=
  (uncappedOwnArcs b l + uncappedHeads b l - 1) / uncappedHeads b l

/-- Certified cycle-separator bound `t*(b, l) = max(k + b + ⌈A / k⌉, k + 2b, G)` for `D*(b, l)`. -/
def uncappedBound (b l : ℕ) : ℕ :=
  max (max (uncappedHeads b l + b + uncappedHeadOwnIn b l) (uncappedHeads b l + 2 * b))
    (uncappedJoints b l)

/-- Admissibility predicates for the uncapped transitive-chain digraph `D*(b, l)`. -/
structure AdmissibleUncapped (b l : ℕ) : Prop where
  b_pos : 0 < b
  two_b_le_l : 2 * b ≤ l
  dvd_deg : 2 * b ∣ l * (l + 1)
  lb_le_heads : l - b ≤ uncappedHeads b l

namespace AdmissibleUncapped

variable {b l : ℕ}

theorem two_b_mul_deg (h : AdmissibleUncapped b l) :
    2 * b * uncappedDegree b l = l * (l + 1) :=
  Nat.mul_div_cancel' h.dvd_deg

theorem l_le_deg (h : AdmissibleUncapped b l) : l ≤ uncappedDegree b l := by
  have hmul := h.two_b_mul_deg
  have h2b : 2 * b ≤ l + 1 := by have := h.two_b_le_l; omega
  have hle : 2 * b * l ≤ 2 * b * uncappedDegree b l := by
    rw [hmul, Nat.mul_comm (2 * b) l]
    exact Nat.mul_le_mul_left l h2b
  exact Nat.le_of_mul_le_mul_left hle (by have := h.b_pos; omega)

theorem deg_eq_add (h : AdmissibleUncapped b l) :
    uncappedDegree b l = l + uncappedHeads b l := by
  unfold uncappedHeads
  have := h.l_le_deg
  omega

theorem b_le_heads (h : AdmissibleUncapped b l) : b ≤ uncappedHeads b l := by
  have := h.two_b_le_l
  have := h.lb_le_heads
  omega

theorem heads_pos (h : AdmissibleUncapped b l) : 0 < uncappedHeads b l :=
  lt_of_lt_of_le h.b_pos h.b_le_heads

theorem l_pos (h : AdmissibleUncapped b l) : 0 < l := by
  have := h.b_pos; have := h.two_b_le_l; omega

theorem halfSides_pos (h : AdmissibleUncapped b l) : 0 < uncappedHalfSides b l := by
  unfold uncappedHalfSides
  apply Nat.div_pos
  · have := h.b_pos; have := h.two_b_le_l; omega
  · have := h.b_pos; omega

theorem joints_pos (h : AdmissibleUncapped b l) : 0 < uncappedJoints b l := by
  unfold uncappedJoints
  exact Nat.mul_pos (by have := h.b_pos; omega) h.halfSides_pos

theorem l_le_joints (h : AdmissibleUncapped b l) : l ≤ uncappedJoints b l := by
  unfold uncappedJoints uncappedHalfSides
  exact le_mul_ceil (by have := h.b_pos; omega) l

theorem chainJointOffset_self (h : AdmissibleUncapped b l) :
    chainJointOffset l l = b * uncappedDegree b l := by
  have h1 := two_mul_chainJointOffset_self l
  have h2 := h.two_b_mul_deg
  rw [Nat.mul_assoc] at h2
  omega

/-- Key remainder-cancellation identity `A = B + b k`. -/
theorem ownArcs_eq_omit_add_mul (h : AdmissibleUncapped b l) :
    uncappedOwnArcs b l = omitStep b + b * uncappedHeads b l := by
  have hA := two_mul_triStep (l - b)
  have hB := two_mul_omitStep b
  have hdeg := h.two_b_mul_deg
  have hadd := h.deg_eq_add
  have hbl : b ≤ l := by have := h.two_b_le_l; omega
  have hb1 : 1 ≤ b := h.b_pos
  suffices h2 : (2 * (uncappedOwnArcs b l : ℤ)) =
      2 * ((omitStep b : ℤ) + (b : ℤ) * (uncappedHeads b l : ℤ)) by
    exact_mod_cast (by linarith : (uncappedOwnArcs b l : ℤ) =
      (omitStep b : ℤ) + (b : ℤ) * (uncappedHeads b l : ℤ))
  unfold uncappedOwnArcs
  have hAz : (2 : ℤ) * (triStep (l - b) : ℤ) = ((l : ℤ) - b) * ((l : ℤ) - b + 1) := by
    have : ((l - b : ℕ) : ℤ) = (l : ℤ) - b := Int.ofNat_sub hbl
    have hA' : (2 * triStep (l - b) : ℤ) = ((l - b) * (l - b + 1) : ℕ) := by exact_mod_cast hA
    push_cast at hA'
    rw [this] at hA'
    linarith
  have hBz : (2 : ℤ) * (omitStep b : ℤ) = (b : ℤ) * ((b : ℤ) - 1) := by
    have : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := Int.ofNat_sub hb1
    have hB' : (2 * omitStep b : ℤ) = (b * (b - 1) : ℕ) := by exact_mod_cast hB
    push_cast at hB'
    rw [this] at hB'
    linarith
  have hdegz : (2 : ℤ) * b * (uncappedDegree b l : ℤ) = (l : ℤ) * ((l : ℤ) + 1) := by
    exact_mod_cast hdeg
  have haddz : (uncappedDegree b l : ℤ) = (l : ℤ) + (uncappedHeads b l : ℤ) := by
    exact_mod_cast hadd
  nlinarith

end AdmissibleUncapped

/-! ## Section 2: Modular Interval Counting and Partition Lemmas -/

/-- On any interval `[s, s + d)` of length `d ≤ M`, reduction modulo `M` (`M > 0`) is injective. -/
theorem mod_injOn_Ico {M s d : ℕ} (_hM : 0 < M) (hd : d ≤ M) :
    Set.InjOn (fun n : ℕ => n % M) (Finset.Ico s (s + d) : Set ℕ) := by
  intro a ha b hb hab
  dsimp only at hab
  simp only [Finset.coe_Ico, Set.mem_Ico] at ha hb
  have hdiv_a := Nat.div_add_mod a M
  have hdiv_b := Nat.div_add_mod b M
  rcases lt_trichotomy (a / M) (b / M) with hlt | heq | hgt
  · exfalso
    have hle : M * (a / M + 1) ≤ M * (b / M) := Nat.mul_le_mul_left M hlt
    have hexp : M * (a / M + 1) = M * (a / M) + M := by ring
    linarith
  · rw [← hdiv_a, ← hdiv_b, heq, hab]
  · exfalso
    have hle : M * (b / M + 1) ≤ M * (a / M) := Nat.mul_le_mul_left M hgt
    have hexp : M * (b / M + 1) = M * (b / M) + M := by ring
    linarith

/-- Image of `[s, s + d)` under `n ↦ (n % M : Fin M)` has cardinality `d` when `d ≤ M`. -/
theorem card_image_Ico_mod_fin {M : ℕ} (hM : 0 < M) (s d : ℕ) (hd : d ≤ M) :
    ((Finset.Ico s (s + d)).image (fun n => (⟨n % M, Nat.mod_lt n hM⟩ : Fin M))).card = d := by
  rw [Finset.card_image_of_injOn]
  · simp
  · intro a ha b hb hab
    exact mod_injOn_Ico hM hd ha hb (congrArg Fin.val hab)

/-- In a full period `[s, s + M)` (`M > 0`), exactly one integer has residue `h < M` modulo `M`. -/
theorem card_filter_Ico_mod_eq_one {M : ℕ} (hM : 0 < M) (s : ℕ) {h : ℕ} (hh : h < M) :
    ((Finset.Ico s (s + M)).filter (fun n => n % M = h)).card = 1 := by
  let img := (Finset.Ico s (s + M)).image (fun n => (⟨n % M, Nat.mod_lt n hM⟩ : Fin M))
  have hcard : img.card = M := card_image_Ico_mod_fin hM s M (le_refl M)
  have huniv : img = Finset.univ := Finset.eq_univ_of_card img (by simp [hcard])
  have hmem : (⟨h, hh⟩ : Fin M) ∈ img := by rw [huniv]; exact Finset.mem_univ _
  rcases Finset.mem_image.mp hmem with ⟨n₀, hn₀, hval⟩
  have hn₀_mod : n₀ % M = h := congrArg Fin.val hval
  have heq : (Finset.Ico s (s + M)).filter (fun n => n % M = h) = {n₀} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hn, hmod⟩
      exact mod_injOn_Ico hM (le_refl M) hn hn₀ (hmod.trans hn₀_mod.symm)
    · rintro rfl
      exact ⟨hn₀, hn₀_mod⟩
  rw [heq, Finset.card_singleton]

/-- Adding `b` full periods of length `k` increases each residue count modulo `k` by `b`. -/
theorem card_filter_range_add_mul_mod {k : ℕ} (hk : 0 < k) {h : ℕ} (hh : h < k) (B b : ℕ) :
    ((Finset.range (B + b * k)).filter (fun n => n % k = h)).card =
      ((Finset.range B).filter (fun n => n % k = h)).card + b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hsplit : B + (b + 1) * k = (B + b * k) + k := by ring
    rw [hsplit]
    have hunion : Finset.range ((B + b * k) + k) =
        Finset.range (B + b * k) ∪ Finset.Ico (B + b * k) ((B + b * k) + k) := by
      simp only [Finset.range_eq_Ico]
      exact (Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (by omega)).symm
    have hdisj : Disjoint (Finset.range (B + b * k))
        (Finset.Ico (B + b * k) ((B + b * k) + k)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2
      omega
    rw [hunion, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj), ih,
      card_filter_Ico_mod_eq_one hk (B + b * k) hh]
    omega

/-- Any residue class modulo `k` (`k > 0`) appears at most `⌈A / k⌉ = (A + k - 1) / k` times
in `[0, A)`. -/
theorem card_filter_range_mod_le_ceil {k : ℕ} (hk : 0 < k) {h : ℕ} (_hh : h < k) (A : ℕ) :
    ((Finset.range A).filter (fun n => n % k = h)).card ≤ (A + k - 1) / k := by
  have hmaps : ∀ n ∈ (Finset.range A).filter (fun n => n % k = h),
      n / k ∈ Finset.range ((A + k - 1) / k) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
    have hA_pos : 0 < A := by omega
    have hdiv := Nat.div_add_mod n k
    have hmul : (n / k + 1) * k ≤ A + k - 1 := by
      have : k * (n / k) ≤ n := by omega
      have : (n / k + 1) * k = k * (n / k) + k := by ring
      omega
    have hle : n / k + 1 ≤ (A + k - 1) / k := (Nat.le_div_iff_mul_le hk).mpr hmul
    omega
  have hinj : Set.InjOn (fun n : ℕ => n / k)
      (((Finset.range A).filter (fun n => n % k = h)) : Set ℕ) := by
    intro n₁ hn₁ n₂ hn₂ hq
    dsimp only at hq
    simp only [Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
    rw [← Nat.div_add_mod n₁ k, ← Nat.div_add_mod n₂ k, hq, hn₁.2, hn₂.2]
  calc ((Finset.range A).filter (fun n => n % k = h)).card
      ≤ (Finset.range ((A + k - 1) / k)).card := Finset.card_le_card_of_injOn (fun n => n / k) hmaps hinj
    _ = (A + k - 1) / k := Finset.card_range _

/-- Partition of `[0, f N)` into pairwise disjoint consecutive blocks `[f i, f (i + 1))`. -/
theorem biUnion_Ico_monotone (f : ℕ → ℕ) (hf0 : f 0 = 0) (hmono : ∀ i, f i ≤ f (i + 1)) :
    ∀ N : ℕ, (Finset.range N).biUnion (fun i => Finset.Ico (f i) (f (i + 1))) =
      Finset.range (f N) := by
  intro N
  induction N with
  | zero => simp [hf0]
  | succ N ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert, ih]
    have h0N : 0 ≤ f N := Nat.zero_le _
    simp only [Finset.range_eq_Ico]
    rw [Finset.union_comm]
    exact Finset.Ico_union_Ico_eq_Ico h0N (hmono N)

theorem monotone_of_step (f : ℕ → ℕ) (hmono : ∀ i, f i ≤ f (i + 1)) :
    ∀ {i j : ℕ}, i ≤ j → f i ≤ f j := by
  intro i j hij
  induction hij with
  | refl => exact le_refl _
  | @step m _ ih => exact le_trans ih (hmono m)

/-- Counting indices `i < N` whose block `[f i, f (i + 1))` (of length `≤ k`) hits residue `h`
modulo `k` equals the count of `n < f N` with `n % k = h`. -/
theorem card_blocks_hitting_mod {k : ℕ} (hk : 0 < k) (f : ℕ → ℕ) (hf0 : f 0 = 0)
    (hstep : ∀ i, f i ≤ f (i + 1)) (N : ℕ) (hlen : ∀ i < N, f (i + 1) - f i ≤ k) (h : ℕ) :
    ((Finset.range N).filter
        (fun i => ((Finset.Ico (f i) (f (i + 1))).filter (fun n => n % k = h)).Nonempty)).card =
      ((Finset.range (f N)).filter (fun n => n % k = h)).card := by
  rw [← biUnion_Ico_monotone f hf0 hstep N, Finset.filter_biUnion]
  have hdisj : ((Finset.range N : Set ℕ)).PairwiseDisjoint
      (fun i => (Finset.Ico (f i) (f (i + 1))).filter (fun n => n % k = h)) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [Finset.mem_filter, Finset.mem_Ico] at hn1 hn2
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hle : f (i + 1) ≤ f j := monotone_of_step f hstep hlt
      omega
    · exact hij rfl
    · have hle : f (j + 1) ≤ f i := monotone_of_step f hstep hgt
      omega
  rw [Finset.card_biUnion hdisj]
  have h01 : ∀ i ∈ Finset.range N,
      ((Finset.Ico (f i) (f (i + 1))).filter (fun n => n % k = h)).card =
        if ((Finset.Ico (f i) (f (i + 1))).filter (fun n => n % k = h)).Nonempty then 1 else 0 := by
    intro i hi
    simp only [Finset.mem_range] at hi
    by_cases hex : ((Finset.Ico (f i) (f (i + 1))).filter (fun n => n % k = h)).Nonempty
    · simp only [hex, ↓reduceIte]
      rcases hex with ⟨n₀, hn₀_mem⟩
      rcases Finset.mem_filter.mp hn₀_mem with ⟨hn₀, hmod₀⟩
      have hd : f (i + 1) = f i + (f (i + 1) - f i) := by
        have := hstep i; omega
      have hsing : (Finset.Ico (f i) (f (i + 1))).filter (fun n => n % k = h) = {n₀} := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hn, hmod⟩
          rw [hd] at hn hn₀
          exact mod_injOn_Ico hk (hlen i hi) hn hn₀ (hmod.trans hmod₀.symm)
        · rintro rfl
          exact ⟨hn₀, hmod₀⟩
      rw [hsing, Finset.card_singleton]
    · simp only [hex, ↓reduceIte]
      rw [Finset.not_nonempty_iff_eq_empty.mp hex, Finset.card_empty]
  rw [Finset.sum_congr rfl h01]
  simp [Finset.sum_boole]

/-- Partner-side involution `0 ↔ 1, 2 ↔ 3, …` on `Fin (2 * p)`. -/
def partnerSide {p : ℕ} (q : Fin (2 * p)) : Fin (2 * p) :=
  ⟨if q.1 % 2 = 0 then q.1 + 1 else q.1 - 1, by
    by_cases h : q.1 % 2 = 0
    · simp [h]; omega
    · simp [h]; omega⟩

theorem partnerSide_involutive {p : ℕ} (q : Fin (2 * p)) :
    partnerSide (partnerSide q) = q := by
  ext
  simp only [partnerSide]
  by_cases h : q.1 % 2 = 0
  · have h1 : ¬((q.1 + 1) % 2 = 0) := by omega
    simp [h, h1]
  · have hqpos : 0 < q.1 := by omega
    have h1 : (q.1 - 1) % 2 = 0 := by omega
    simp [h, h1]
    omega

theorem partnerSide_ne_self {p : ℕ} (q : Fin (2 * p)) :
    partnerSide q ≠ q := by
  intro heq
  have hval := congrArg Fin.val heq
  simp only [partnerSide] at hval
  by_cases h : q.1 % 2 = 0
  · simp [h] at hval
  · simp [h] at hval; omega

theorem partnerSide_eq_iff {p : ℕ} (q₁ q₂ : Fin (2 * p)) :
    partnerSide q₁ = q₂ ↔ q₁ = partnerSide q₂ := by
  constructor
  · rintro rfl; exact (partnerSide_involutive q₁).symm
  · rintro rfl; exact partnerSide_involutive q₂

/-! ## Section 3: Vertex Type and Arc Relation of `D*(b, l)` -/

/-- The three vertex kinds within one side `(c, q)` of `D*(b, l)`. -/
inductive SideVertex (k l b : ℕ) where
  | head : Fin k → SideVertex k l b
  | chain : Fin l → SideVertex k l b
  | joint : Fin b → SideVertex k l b
  deriving DecidableEq

/-- Equivalence of `SideVertex k l b` with `(Fin k ⊕ Fin l) ⊕ Fin b` for `Fintype`. -/
def sideVertexEquiv (k l b : ℕ) : SideVertex k l b ≃ (Fin k ⊕ Fin l) ⊕ Fin b where
  toFun
    | .head h => .inl (.inl h)
    | .chain i => .inl (.inr i)
    | .joint g => .inr g
  invFun
    | .inl (.inl h) => .head h
    | .inl (.inr i) => .chain i
    | .inr g => .joint g
  left_inv v := by cases v <;> rfl
  right_inv s := by rcases s with ((h | i) | g) <;> rfl

instance instFintypeSideVertex (k l b : ℕ) : Fintype (SideVertex k l b) :=
  Fintype.ofEquiv ((Fin k ⊕ Fin l) ⊕ Fin b) (sideVertexEquiv k l b).symm

/-- Full vertex type `(stage, side, kind)` of `D*(b, l)`. -/
abbrev UncappedVertex (b l : ℕ) : Type :=
  Fin 2 × Fin (2 * uncappedHalfSides b l) × SideVertex (uncappedHeads b l) l b

/-- Opposite stage `1 - c` in `Fin 2`. -/
def oppStage (c : Fin 2) : Fin 2 :=
  ⟨1 - c.1, by omega⟩

theorem oppStage_ne_self (c : Fin 2) : oppStage c ≠ c := by
  intro heq
  have h := congrArg Fin.val heq
  simp [oppStage] at h
  omega

theorem oppStage_involutive (c : Fin 2) : oppStage (oppStage c) = c := by
  ext; simp [oppStage]; omega

theorem eq_oppStage_iff (c₁ c₂ : Fin 2) : c₂ = oppStage c₁ ↔ c₁ = oppStage c₂ := by
  constructor
  · rintro rfl; exact (oppStage_involutive c₁).symm
  · rintro rfl; exact (oppStage_involutive c₂).symm

/-- Predicate for Rule A2 (`b ≤ i` and `[triStep (i - b), triStep (i - b + 1))` hits `h mod k`). -/
def ruleA2Pred (b l : ℕ) (i : Fin l) (h : Fin (uncappedHeads b l)) : Prop :=
  b ≤ i.1 ∧
    ((Finset.Ico (triStep (i.1 - b)) (triStep (i.1 - b + 1))).filter
      (fun n => n % uncappedHeads b l = h.1)).Nonempty

/-- Omission predicate for Rule A3 (`i < b` and `[omitStep (b - 1 - i), omitStep (b - i))`
hits `h mod k`). -/
def ruleA3OmitPred (b l : ℕ) (i : Fin l) (h : Fin (uncappedHeads b l)) : Prop :=
  i.1 < b ∧
    ((Finset.Ico (omitStep (b - 1 - i.1)) (omitStep (b - 1 - i.1 + 1))).filter
      (fun n => n % uncappedHeads b l = h.1)).Nonempty

/-- Predicate for Rule A6 (`1 ≤ (h₂ + k - h₁) % k ≤ k - b`). -/
def ruleA6Pred (b l : ℕ) (h₁ h₂ : Fin (uncappedHeads b l)) : Prop :=
  let k := uncappedHeads b l
  let d := (h₂.1 + k - h₁.1) % k
  1 ≤ d ∧ d ≤ k - b

/-- Predicate for Rule A8 (joint `(q₁, g)` of opposite stage points to chain `(q₂, j)`). -/
def ruleA8Pred (b l : ℕ) (q₁ : Fin (2 * uncappedHalfSides b l)) (g : Fin b)
    (q₂ : Fin (2 * uncappedHalfSides b l)) (j : Fin l) : Prop :=
  let G := uncappedJoints b l
  ((Finset.Ico (chainJointOffset l j.1) (chainJointOffset l (j.1 + 1))).filter
    (fun n => (b * q₂.1 + n) % G = b * q₁.1 + g.1)).Nonempty

instance instDecidableRuleA2Pred (b l : ℕ) (i : Fin l) (h : Fin (uncappedHeads b l)) :
    Decidable (ruleA2Pred b l i h) := by
  unfold ruleA2Pred; infer_instance

instance instDecidableRuleA3OmitPred (b l : ℕ) (i : Fin l) (h : Fin (uncappedHeads b l)) :
    Decidable (ruleA3OmitPred b l i h) := by
  unfold ruleA3OmitPred; infer_instance

instance instDecidableRuleA6Pred (b l : ℕ) (h₁ h₂ : Fin (uncappedHeads b l)) :
    Decidable (ruleA6Pred b l h₁ h₂) := by
  unfold ruleA6Pred; infer_instance

instance instDecidableRuleA8Pred (b l : ℕ) (q₁ : Fin (2 * uncappedHalfSides b l)) (g : Fin b)
    (q₂ : Fin (2 * uncappedHalfSides b l)) (j : Fin l) :
    Decidable (ruleA8Pred b l q₁ g q₂ j) := by
  unfold ruleA8Pred; infer_instance

/-- Arc relation of the uncapped transitive-chain digraph `D*(b, l)` (Rules A1–A8). -/
def uncappedAdj (b l : ℕ) (u w : UncappedVertex b l) : Prop :=
  match u, w with
  | (c₁, q₁, .chain i), (c₂, q₂, .chain j) =>
      c₁ = c₂ ∧ q₁ = q₂ ∧ i.1 < j.1
  | (c₁, q₁, .chain i), (c₂, q₂, .head h) =>
      c₁ = c₂ ∧ ((q₁ = q₂ ∧ ruleA2Pred b l i h) ∨
        (q₂ = partnerSide q₁ ∧ ¬ruleA3OmitPred b l i h))
  | (c₁, q₁, .chain _), (c₂, q₂, .joint _) =>
      c₁ = c₂ ∧ q₁ = q₂
  | (c₁, q₁, .head _), (c₂, q₂, .chain _) =>
      c₁ = c₂ ∧ q₁ = q₂
  | (c₁, q₁, .head h₁), (c₂, q₂, .head h₂) =>
      c₁ = c₂ ∧ q₂ = partnerSide q₁ ∧ ruleA6Pred b l h₁ h₂
  | (c₁, q₁, .head _), (c₂, q₂, .joint _) =>
      c₁ = c₂ ∧ q₁ = q₂
  | (c₁, q₁, .joint g), (c₂, q₂, .chain j) =>
      c₂ = oppStage c₁ ∧ ruleA8Pred b l q₁ g q₂ j
  | (_, _, .joint _), (_, _, .head _) => False
  | (_, _, .joint _), (_, _, .joint _) => False

instance instDecidableRelUncappedAdj (b l : ℕ) : DecidableRel (uncappedAdj b l) := by
  intro u w
  rcases u with ⟨c₁, q₁, k₁⟩
  rcases w with ⟨c₂, q₂, k₂⟩
  cases k₁ <;> cases k₂ <;> simp only [uncappedAdj] <;> infer_instance

theorem uncappedAdj_loopless (b l : ℕ) (v : UncappedVertex b l) : ¬uncappedAdj b l v v := by
  rcases v with ⟨c, q, kv⟩
  cases kv with
  | head h =>
    simp only [uncappedAdj]
    rintro ⟨-, hpart, -⟩
    exact partnerSide_ne_self q hpart.symm
  | chain i =>
    simp only [uncappedAdj]
    omega
  | joint g =>
    simp [uncappedAdj]

/-- The uncapped transitive-chain simple digraph `D*(b, l)`. -/
def uncappedDigraph (b l : ℕ) : Digraph (UncappedVertex b l) where
  Adj := uncappedAdj b l
  loopless := uncappedAdj_loopless b l

instance instDecidableRelUncappedDigraphAdj (b l : ℕ) :
    DecidableRel (uncappedDigraph b l).Adj :=
  instDecidableRelUncappedAdj b l

theorem ncard_setOf_eq_card_filter {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    {x : α | P x}.ncard = (Finset.univ.filter P).card := by
  rw [← Set.ncard_coe_finset (Finset.univ.filter P)]
  congr 1
  ext x
  simp

/-! ## Section 4: Degree Counting Lemmas and `r`-Regularity of `D*(b, l)` -/

theorem card_filter_prod {α β : Type*} [Fintype α] [Fintype β]
    (Q : α × β → Prop) [DecidablePred Q] :
    (Finset.univ.filter Q).card =
      ∑ a : α, (Finset.univ.filter (fun b : β => Q (a, b))).card := by
  simp only [Finset.card_filter]
  rw [← Finset.univ_product_univ, Finset.sum_product]

theorem card_filter_sideVertex {k l b : ℕ} (R : SideVertex k l b → Prop) [DecidablePred R] :
    (Finset.univ.filter R).card =
      (Finset.univ.filter (fun h : Fin k => R (.head h))).card +
      (Finset.univ.filter (fun i : Fin l => R (.chain i))).card +
      (Finset.univ.filter (fun g : Fin b => R (.joint g))).card := by
  classical
  have huniv : (Finset.univ : Finset (SideVertex k l b)) =
      (Finset.univ.image SideVertex.head ∪ Finset.univ.image SideVertex.chain) ∪
        Finset.univ.image SideVertex.joint := by
    ext v
    cases v <;> simp
  have hd1 : Disjoint (Finset.univ.image (SideVertex.head : Fin k → SideVertex k l b))
      (Finset.univ.image SideVertex.chain) := by
    rw [Finset.disjoint_left]
    rintro _ h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, -, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, -, hEq⟩
    cases hEq
  have hd2 : Disjoint (Finset.univ.image (SideVertex.head : Fin k → SideVertex k l b) ∪
        Finset.univ.image SideVertex.chain)
      (Finset.univ.image SideVertex.joint) := by
    rw [Finset.disjoint_left]
    rintro v h1 h2
    rcases Finset.mem_image.mp h2 with ⟨_, -, rfl⟩
    rcases Finset.mem_union.mp h1 with h1 | h1
    · rcases Finset.mem_image.mp h1 with ⟨_, -, hEq⟩; cases hEq
    · rcases Finset.mem_image.mp h1 with ⟨_, -, hEq⟩; cases hEq
  rw [huniv, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd2),
    Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd1)]
  have hc1 : ((Finset.univ.image (SideVertex.head : Fin k → SideVertex k l b)).filter R).card =
      (Finset.univ.filter (fun h : Fin k => R (.head h))).card := by
    rw [Finset.filter_image, Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)]
  have hc2 : ((Finset.univ.image (SideVertex.chain : Fin l → SideVertex k l b)).filter R).card =
      (Finset.univ.filter (fun i : Fin l => R (.chain i))).card := by
    rw [Finset.filter_image, Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)]
  have hc3 : ((Finset.univ.image (SideVertex.joint : Fin b → SideVertex k l b)).filter R).card =
      (Finset.univ.filter (fun g : Fin b => R (.joint g))).card := by
    rw [Finset.filter_image, Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)]
  rw [hc1, hc2, hc3]

theorem card_filter_uncappedVertex {b l : ℕ}
    (P : UncappedVertex b l → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      ∑ c : Fin 2, ∑ q : Fin (2 * uncappedHalfSides b l),
        ((Finset.univ.filter (fun h : Fin (uncappedHeads b l) => P (c, q, .head h))).card +
         (Finset.univ.filter (fun i : Fin l => P (c, q, .chain i))).card +
         (Finset.univ.filter (fun g : Fin b => P (c, q, .joint g))).card) := by
  rw [card_filter_prod]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [card_filter_prod]
  refine Finset.sum_congr rfl fun q _ => ?_
  exact card_filter_sideVertex (fun sv => P (c, q, sv))

/-- Number of `j : Fin l` with `i < j` is `l - 1 - i`. -/
theorem card_fin_gt {l : ℕ} (i : Fin l) :
    (Finset.univ.filter (fun j : Fin l => i.1 < j.1)).card = l - 1 - i.1 := by
  have heq : (Finset.univ.filter (fun j : Fin l => i.1 < j.1)).image Fin.val =
      Finset.Ico (i.1 + 1) l := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    constructor
    · rintro ⟨j, hij, rfl⟩; exact ⟨hij, j.2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨m, h2⟩, h1, rfl⟩
  have hcard := congrArg Finset.card heq
  rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Ico] at hcard
  omega

/-- Number of `i : Fin l` with `i < j` is `j`. -/
theorem card_fin_lt {l : ℕ} (j : Fin l) :
    (Finset.univ.filter (fun i : Fin l => i.1 < j.1)).card = j.1 := by
  have heq : (Finset.univ.filter (fun i : Fin l => i.1 < j.1)).image Fin.val =
      Finset.range j.1 := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨i, hij, rfl⟩; exact hij
    · intro hm; exact ⟨⟨m, lt_trans hm j.2⟩, hm, rfl⟩
  have hcard := congrArg Finset.card heq
  rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at hcard
  exact hcard

/-- Helper: filtering `h : Fin M` by `((Ico s (s + d)).filter (n % M = h)).Nonempty` equals
the image of `Ico s (s + d)` under `n ↦ n % M`, hence has cardinality `d` when `d ≤ M`. -/
theorem card_fin_hit_by_Ico_mod {M : ℕ} (hM : 0 < M) (s d : ℕ) (hd : d ≤ M) :
    (Finset.univ.filter (fun h : Fin M =>
      ((Finset.Ico s (s + d)).filter (fun n => n % M = h.1)).Nonempty)).card = d := by
  have heq : Finset.univ.filter (fun h : Fin M =>
        ((Finset.Ico s (s + d)).filter (fun n => n % M = h.1)).Nonempty) =
      (Finset.Ico s (s + d)).image (fun n => (⟨n % M, Nat.mod_lt n hM⟩ : Fin M)) := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.Nonempty, Finset.mem_image]
    constructor
    · rintro ⟨n, hn, hmod⟩
      refine ⟨n, hn, ?_⟩
      ext; exact hmod
    · rintro ⟨n, hn, hEq⟩
      exact ⟨n, hn, congrArg Fin.val hEq⟩
  rw [heq]
  exact card_image_Ico_mod_fin hM s d hd

/-- Rule A2 out-degree from `L(c, q, i)`: `0` if `i < b`, and `i - b + 1` if `b ≤ i`. -/
theorem card_ruleA2_out {b l : ℕ} (hadm : AdmissibleUncapped b l) (i : Fin l) :
    (Finset.univ.filter (fun h : Fin (uncappedHeads b l) => ruleA2Pred b l i h)).card =
      if b ≤ i.1 then i.1 - b + 1 else 0 := by
  unfold ruleA2Pred
  by_cases hbi : b ≤ i.1
  · simp only [hbi, true_and, ↓reduceIte]
    have hstep : triStep (i.1 - b + 1) = triStep (i.1 - b) + (i.1 - b + 1) := rfl
    rw [hstep]
    apply card_fin_hit_by_Ico_mod hadm.heads_pos
    have := hadm.lb_le_heads
    have := i.2
    omega
  · simp [hbi]

/-- Rule A3 out-degree from `L(c, q, i)`: `k - (b - 1 - i)` if `i < b`, and `k` if `b ≤ i`. -/
theorem card_ruleA3_out {b l : ℕ} (hadm : AdmissibleUncapped b l) (i : Fin l) :
    (Finset.univ.filter (fun h : Fin (uncappedHeads b l) => ¬ruleA3OmitPred b l i h)).card =
      if i.1 < b then uncappedHeads b l - (b - 1 - i.1) else uncappedHeads b l := by
  have hcompl : (Finset.univ.filter (fun h : Fin (uncappedHeads b l) => ruleA3OmitPred b l i h)).card +
      (Finset.univ.filter (fun h : Fin (uncappedHeads b l) => ¬ruleA3OmitPred b l i h)).card =
      uncappedHeads b l := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
    have hunion : Finset.univ.filter (fun h : Fin (uncappedHeads b l) => ruleA3OmitPred b l i h) ∪
        Finset.univ.filter (fun h : Fin (uncappedHeads b l) => ¬ruleA3OmitPred b l i h) =
        Finset.univ := by
      ext h; by_cases hp : ruleA3OmitPred b l i h <;> simp [hp]
    rw [hunion, Finset.card_univ, Fintype.card_fin]
  by_cases hib : i.1 < b
  · simp only [hib, ↓reduceIte]
    have homit : (Finset.univ.filter
        (fun h : Fin (uncappedHeads b l) => ruleA3OmitPred b l i h)).card = b - 1 - i.1 := by
      unfold ruleA3OmitPred
      simp only [hib, true_and]
      have hstep : omitStep (b - 1 - i.1 + 1) = omitStep (b - 1 - i.1) + (b - 1 - i.1) := rfl
      rw [hstep]
      apply card_fin_hit_by_Ico_mod hadm.heads_pos
      have := hadm.b_le_heads
      omega
    omega
  · simp only [hib, ↓reduceIte]
    have homit : (Finset.univ.filter
        (fun h : Fin (uncappedHeads b l) => ruleA3OmitPred b l i h)).card = 0 := by
      unfold ruleA3OmitPred
      simp [hib]
    omega

/-- Rule A6 out-degree from `K(c, q, h₁)` equals `k - b`. -/
theorem card_ruleA6_out {b l : ℕ} (hadm : AdmissibleUncapped b l)
    (h₁ : Fin (uncappedHeads b l)) :
    (Finset.univ.filter (fun h₂ : Fin (uncappedHeads b l) => ruleA6Pred b l h₁ h₂)).card =
      uncappedHeads b l - b := by
  let k := uncappedHeads b l
  have hk : 0 < k := hadm.heads_pos
  have hbk : b ≤ k := hadm.b_le_heads
  have hb1 : 1 ≤ b := hadm.b_pos
  have heq : Finset.univ.filter (fun h₂ : Fin k => ruleA6Pred b l h₁ h₂) =
      (Finset.Ico (h₁.1 + 1) (h₁.1 + 1 + (k - b))).image
        (fun n => (⟨n % k, Nat.mod_lt n hk⟩ : Fin k)) := by
    ext h₂
    rw [Finset.mem_filter, Finset.mem_image]
    simp only [Finset.mem_univ, true_and, Finset.mem_Ico]
    unfold ruleA6Pred
    dsimp only
    constructor
    · rintro ⟨hd1, hd2⟩
      dsimp only [k] at hd1 hd2 ⊢
      refine ⟨h₁.1 + (h₂.1 + uncappedHeads b l - h₁.1) % uncappedHeads b l, ⟨by omega, by omega⟩, ?_⟩
      ext
      dsimp only
      by_cases hle : h₁.1 ≤ h₂.1
      · have hsub : h₂.1 + uncappedHeads b l - h₁.1 = uncappedHeads b l + (h₂.1 - h₁.1) := by omega
        have hlt : h₂.1 - h₁.1 < uncappedHeads b l := by dsimp [k] at hbk; omega
        rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
        have : h₁.1 + (h₂.1 - h₁.1) = h₂.1 := by omega
        rw [this, Nat.mod_eq_of_lt h₂.2]
      · have hsub : h₂.1 + uncappedHeads b l - h₁.1 = h₂.1 + (uncappedHeads b l - h₁.1) := by
          have := h₁.2; omega
        have hlt : h₂.1 + (uncappedHeads b l - h₁.1) < uncappedHeads b l := by
          have := h₁.2; omega
        rw [hsub, Nat.mod_eq_of_lt hlt]
        have : h₁.1 + (h₂.1 + (uncappedHeads b l - h₁.1)) = uncappedHeads b l + h₂.1 := by
          have := h₁.2; omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt h₂.2]
    · rintro ⟨n, ⟨hn1, hn2⟩, hEq⟩
      have hmod : n % k = h₂.1 := congrArg Fin.val hEq
      let d := n - h₁.1
      have hd_range : 1 ≤ d ∧ d ≤ k - b := by omega
      have hd_lt : d < k := by omega
      have hn_eq : n = h₁.1 + d := by omega
      rw [hn_eq] at hmod
      by_cases hsum : h₁.1 + d < k
      · have hh2 : h₂.1 = h₁.1 + d := by
          calc h₂.1 = (h₁.1 + d) % k := hmod.symm
            _ = h₁.1 + d := Nat.mod_eq_of_lt hsum
        have hdiff : h₂.1 + k - h₁.1 = k + d := by omega
        dsimp only [k] at hdiff hd_lt hd_range ⊢
        rw [hdiff, Nat.add_mod_left, Nat.mod_eq_of_lt hd_lt]
        exact hd_range
      · have hlt2 : h₁.1 + d - k < k := by omega
        have hmod2 : (k + (h₁.1 + d - k)) % k = h₂.1 := by
          have hsplit : h₁.1 + d = k + (h₁.1 + d - k) := by omega
          exact hsplit ▸ hmod
        have hh2 : h₂.1 = h₁.1 + d - k := by
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlt2] at hmod2
          exact hmod2.symm
        have hdiff : h₂.1 + k - h₁.1 = d := by omega
        dsimp only [k] at hdiff hd_lt hd_range ⊢
        rw [hdiff, Nat.mod_eq_of_lt hd_lt]
        exact hd_range
  rw [heq]
  exact card_image_Ico_mod_fin hk (h₁.1 + 1) (k - b) (by omega)

/-- Rule A6 in-degree into `K(c, q, h₂)` equals `k - b`. -/
theorem card_ruleA6_in {b l : ℕ} (hadm : AdmissibleUncapped b l)
    (h₂ : Fin (uncappedHeads b l)) :
    (Finset.univ.filter (fun h₁ : Fin (uncappedHeads b l) => ruleA6Pred b l h₁ h₂)).card =
      uncappedHeads b l - b := by
  let k := uncappedHeads b l
  have hk : 0 < k := hadm.heads_pos
  have hbk : b ≤ k := hadm.b_le_heads
  have hb1 : 1 ≤ b := hadm.b_pos
  have heq : Finset.univ.filter (fun h₁ : Fin k => ruleA6Pred b l h₁ h₂) =
      (Finset.Ico (h₂.1 + b) (h₂.1 + b + (k - b))).image
        (fun n => (⟨n % k, Nat.mod_lt n hk⟩ : Fin k)) := by
    ext h₁
    rw [Finset.mem_filter, Finset.mem_image]
    simp only [Finset.mem_univ, true_and, Finset.mem_Ico]
    unfold ruleA6Pred
    dsimp only
    constructor
    · rintro ⟨hd1, hd2⟩
      dsimp only [k] at hd1 hd2 hbk ⊢
      refine ⟨h₂.1 + uncappedHeads b l - (h₂.1 + uncappedHeads b l - h₁.1) % uncappedHeads b l,
        ⟨by omega, by omega⟩, ?_⟩
      ext
      dsimp only
      by_cases hle : h₁.1 ≤ h₂.1
      · have hsub : h₂.1 + uncappedHeads b l - h₁.1 = uncappedHeads b l + (h₂.1 - h₁.1) := by omega
        have hlt : h₂.1 - h₁.1 < uncappedHeads b l := by have := h₂.2; omega
        rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
        have : h₂.1 + uncappedHeads b l - (h₂.1 - h₁.1) = uncappedHeads b l + h₁.1 := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt h₁.2]
      · have hsub : h₂.1 + uncappedHeads b l - h₁.1 = h₂.1 + (uncappedHeads b l - h₁.1) := by
          have := h₁.2; omega
        have hlt : h₂.1 + (uncappedHeads b l - h₁.1) < uncappedHeads b l := by
          have := h₁.2; omega
        rw [hsub, Nat.mod_eq_of_lt hlt]
        have : h₂.1 + uncappedHeads b l - (h₂.1 + (uncappedHeads b l - h₁.1)) = h₁.1 := by
          have := h₁.2; omega
        rw [this, Nat.mod_eq_of_lt h₁.2]
    · rintro ⟨n, ⟨hn1, hn2⟩, hEq⟩
      have hmod : n % k = h₁.1 := congrArg Fin.val hEq
      let d := h₂.1 + k - n
      have hd_range : 1 ≤ d ∧ d ≤ k - b := by omega
      have hd_lt : d < k := by omega
      have hn_eq : n = h₂.1 + k - d := by omega
      rw [hn_eq] at hmod
      by_cases hcmp : d ≤ h₂.1
      · have hlt2 : h₂.1 - d < k := by omega
        have hmod2 : (k + (h₂.1 - d)) % k = h₁.1 := by
          have hsplit : h₂.1 + k - d = k + (h₂.1 - d) := by omega
          exact hsplit ▸ hmod
        have hh1 : h₁.1 = h₂.1 - d := by
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlt2] at hmod2
          exact hmod2.symm
        have hdiff : h₂.1 + k - h₁.1 = k + d := by omega
        dsimp only [k] at hdiff hd_lt hd_range ⊢
        rw [hdiff, Nat.add_mod_left, Nat.mod_eq_of_lt hd_lt]
        exact hd_range
      · have hlt2 : h₂.1 + k - d < k := by omega
        have hh1 : h₁.1 = h₂.1 + k - d := by
          calc h₁.1 = (h₂.1 + k - d) % k := hmod.symm
            _ = h₂.1 + k - d := Nat.mod_eq_of_lt hlt2
        have hdiff : h₂.1 + k - h₁.1 = d := by omega
        dsimp only [k] at hdiff hd_lt hd_range ⊢
        rw [hdiff, Nat.mod_eq_of_lt hd_lt]
        exact hd_range
  rw [heq]
  exact card_image_Ico_mod_fin hk (h₂.1 + b) (k - b) (by omega)

/-- Rule A2 in-degree into `K(c, q, h₀)` equals the count of `n < A` with `n % k = h₀`. -/
theorem card_ruleA2_in {b l : ℕ} (hadm : AdmissibleUncapped b l)
    (h₀ : Fin (uncappedHeads b l)) :
    (Finset.univ.filter (fun i : Fin l => ruleA2Pred b l i h₀)).card =
      ((Finset.range (uncappedOwnArcs b l)).filter
        (fun n => n % uncappedHeads b l = h₀.1)).card := by
  let k := uncappedHeads b l
  have hk : 0 < k := hadm.heads_pos
  have hbl : b ≤ l := by have := hadm.two_b_le_l; omega
  have himg : (Finset.univ.filter (fun i : Fin l => ruleA2Pred b l i h₀)).image
      (fun i : Fin l => i.1 - b) =
      (Finset.range (l - b)).filter (fun m =>
        ((Finset.Ico (triStep m) (triStep (m + 1))).filter (fun n => n % k = h₀.1)).Nonempty) := by
    ext m
    rw [Finset.mem_image, Finset.mem_filter]
    simp only [Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [Finset.mem_filter] at hi
      rcases hi with ⟨-, hbi, hne⟩
      exact ⟨by omega, hne⟩
    · rintro ⟨hm, hne⟩
      refine ⟨⟨m + b, by omega⟩, ?_, by dsimp only; omega⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      unfold ruleA2Pred
      dsimp only
      refine ⟨by omega, ?_⟩
      have hsub : m + b - b = m := by omega
      rw [hsub]
      exact hne
  have hinj : Set.InjOn (fun i : Fin l => i.1 - b)
      ((Finset.univ.filter (fun i : Fin l => ruleA2Pred b l i h₀)) : Set (Fin l)) := by
    intro i₁ hi₁ i₂ hi₂ heq
    dsimp only at heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    have h1 := hi₁.1
    have h2 := hi₂.1
    ext; omega
  have hcard : (Finset.univ.filter (fun i : Fin l => ruleA2Pred b l i h₀)).card =
      ((Finset.range (l - b)).filter (fun m =>
        ((Finset.Ico (triStep m) (triStep (m + 1))).filter
          (fun n => n % k = h₀.1)).Nonempty)).card := by
    rw [← Finset.card_image_of_injOn hinj, himg]
  rw [hcard]
  exact card_blocks_hitting_mod hk triStep rfl (fun m => by simp [triStep]) (l - b)
    (fun m hm => by simp only [triStep]; have := hadm.lb_le_heads; omega) h₀.1

/-- Bound `|B_v| ≤ ⌈A / k⌉` on own-chain in-neighbours of any head `K(c, q, h₀)`. -/
theorem card_ruleA2_in_le_headOwnIn {b l : ℕ} (hadm : AdmissibleUncapped b l)
    (h₀ : Fin (uncappedHeads b l)) :
    (Finset.univ.filter (fun i : Fin l => ruleA2Pred b l i h₀)).card ≤
      uncappedHeadOwnIn b l := by
  rw [card_ruleA2_in hadm h₀]
  exact card_filter_range_mod_le_ceil hadm.heads_pos h₀.2 (uncappedOwnArcs b l)

/-- Omitted partner-chain count for `K(c, q, h₀)` equals the count of `n < B` with `n % k = h₀`. -/
theorem card_ruleA3_omit_in {b l : ℕ} (hadm : AdmissibleUncapped b l)
    (h₀ : Fin (uncappedHeads b l)) :
    (Finset.univ.filter (fun i : Fin l => ruleA3OmitPred b l i h₀)).card =
      ((Finset.range (omitStep b)).filter (fun n => n % uncappedHeads b l = h₀.1)).card := by
  let k := uncappedHeads b l
  have hk : 0 < k := hadm.heads_pos
  have hbl : b ≤ l := by have := hadm.two_b_le_l; omega
  have himg : (Finset.univ.filter (fun i : Fin l => ruleA3OmitPred b l i h₀)).image
      (fun i : Fin l => b - 1 - i.1) =
      (Finset.range b).filter (fun m =>
        ((Finset.Ico (omitStep m) (omitStep (m + 1))).filter
          (fun n => n % k = h₀.1)).Nonempty) := by
    ext m
    rw [Finset.mem_image, Finset.mem_filter]
    simp only [Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [Finset.mem_filter] at hi
      rcases hi with ⟨-, hib, hne⟩
      exact ⟨by omega, hne⟩
    · rintro ⟨hm, hne⟩
      refine ⟨⟨b - 1 - m, by omega⟩, ?_, by dsimp only; omega⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      unfold ruleA3OmitPred
      dsimp only
      refine ⟨by omega, ?_⟩
      have hsub : b - 1 - (b - 1 - m) = m := by omega
      rw [hsub]
      exact hne
  have hinj : Set.InjOn (fun i : Fin l => b - 1 - i.1)
      ((Finset.univ.filter (fun i : Fin l => ruleA3OmitPred b l i h₀)) : Set (Fin l)) := by
    intro i₁ hi₁ i₂ hi₂ heq
    dsimp only at heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    have h1 := hi₁.1
    have h2 := hi₂.1
    ext; omega
  have hcard : (Finset.univ.filter (fun i : Fin l => ruleA3OmitPred b l i h₀)).card =
      ((Finset.range b).filter (fun m =>
        ((Finset.Ico (omitStep m) (omitStep (m + 1))).filter
          (fun n => n % k = h₀.1)).Nonempty)).card := by
    rw [← Finset.card_image_of_injOn hinj, himg]
  rw [hcard]
  exact card_blocks_hitting_mod hk omitStep rfl (fun m => by simp [omitStep]) b
    (fun m hm => by simp only [omitStep]; have := hadm.b_le_heads; omega) h₀.1

/-- Remainder cancellation: Rule A2 in-degree plus Rule A3 in-degree into `K(c, q, h₀)`
equals `l + b`. -/
theorem card_ruleA2_add_ruleA3_in {b l : ℕ} (hadm : AdmissibleUncapped b l)
    (h₀ : Fin (uncappedHeads b l)) :
    (Finset.univ.filter (fun i : Fin l => ruleA2Pred b l i h₀)).card +
      (Finset.univ.filter (fun i : Fin l => ¬ruleA3OmitPred b l i h₀)).card = l + b := by
  have hcompl : (Finset.univ.filter (fun i : Fin l => ruleA3OmitPred b l i h₀)).card +
      (Finset.univ.filter (fun i : Fin l => ¬ruleA3OmitPred b l i h₀)).card = l := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
    have hunion : Finset.univ.filter (fun i : Fin l => ruleA3OmitPred b l i h₀) ∪
        Finset.univ.filter (fun i : Fin l => ¬ruleA3OmitPred b l i h₀) = Finset.univ := by
      ext i; by_cases hp : ruleA3OmitPred b l i h₀ <;> simp [hp]
    rw [hunion, Finset.card_univ, Fintype.card_fin]
  have hA := card_ruleA2_in hadm h₀
  have hB := card_ruleA3_omit_in hadm h₀
  rw [hadm.ownArcs_eq_omit_add_mul,
    card_filter_range_add_mul_mod hadm.heads_pos h₀.2 (omitStep b) b] at hA
  omega

/-- Rule A8 in-degree into `L(c, q₂, j)` across all opposite-stage joints `(q₁, g)` equals
`l - j`. -/
theorem card_ruleA8_in {b l : ℕ} (hadm : AdmissibleUncapped b l)
    (q₂ : Fin (2 * uncappedHalfSides b l)) (j : Fin l) :
    ∑ q₁ : Fin (2 * uncappedHalfSides b l),
      (Finset.univ.filter (fun g : Fin b => ruleA8Pred b l q₁ g q₂ j)).card = l - j.1 := by
  rw [← card_filter_prod (Q := fun qg : Fin (2 * uncappedHalfSides b l) × Fin b =>
    ruleA8Pred b l qg.1 qg.2 q₂ j)]
  let G := uncappedJoints b l
  have hG : 0 < G := hadm.joints_pos
  have hb : 0 < b := hadm.b_pos
  have hG_eq : G = b * (2 * uncappedHalfSides b l) := by
    dsimp [G, uncappedJoints]; ring
  have himg : ((Finset.univ : Finset (Fin (2 * uncappedHalfSides b l) × Fin b)).filter
      (fun qg => ruleA8Pred b l qg.1 qg.2 q₂ j)).image
        (fun qg => (⟨b * qg.1.1 + qg.2.1, by
          have h1 : qg.1.1 + 1 ≤ 2 * uncappedHalfSides b l := qg.1.2
          have h2 : b * (qg.1.1 + 1) ≤ b * (2 * uncappedHalfSides b l) :=
            Nat.mul_le_mul_left b h1
          have h3 : b * (qg.1.1 + 1) = b * qg.1.1 + b := by ring
          have := qg.2.2
          omega⟩ : Fin G)) =
      (Finset.Ico (b * q₂.1 + chainJointOffset l j.1)
        (b * q₂.1 + chainJointOffset l j.1 + (l - j.1))).image
          (fun m => (⟨m % G, Nat.mod_lt m hG⟩ : Fin G)) := by
    ext t
    rw [Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨⟨q₁, g⟩, hmem, rfl⟩
      rw [Finset.mem_filter] at hmem
      rcases hmem.2 with ⟨n, hn⟩
      rcases Finset.mem_filter.mp hn with ⟨hn_ico, hmod⟩
      rw [Finset.mem_Ico] at hn_ico
      simp only [chainJointOffset] at hn_ico
      refine ⟨b * q₂.1 + n, ?_, ?_⟩
      · rw [Finset.mem_Ico]; omega
      · ext; exact hmod
    · rintro ⟨m, hm_ico, hEq⟩
      rw [Finset.mem_Ico] at hm_ico
      have ht_mod : m % G = t.1 := congrArg Fin.val hEq
      have hq1_lt : t.1 / b < 2 * uncappedHalfSides b l := by
        apply Nat.div_lt_of_lt_mul
        have := t.2
        omega
      let q₁ : Fin (2 * uncappedHalfSides b l) := ⟨t.1 / b, hq1_lt⟩
      let g : Fin b := ⟨t.1 % b, Nat.mod_lt t.1 hb⟩
      have ht_decomp : b * q₁.1 + g.1 = t.1 := Nat.div_add_mod t.1 b
      refine ⟨(q₁, g), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ⟨m - b * q₂.1, ?_⟩⟩
        rw [Finset.mem_filter, Finset.mem_Ico]
        simp only [chainJointOffset]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        have hm_eq : b * q₂.1 + (m - b * q₂.1) = m := by omega
        rw [hm_eq, ht_mod, ht_decomp]
      · ext; exact ht_decomp
  have hinj : Set.InjOn (fun qg : Fin (2 * uncappedHalfSides b l) × Fin b =>
      (⟨b * qg.1.1 + qg.2.1, by
        have h1 : qg.1.1 + 1 ≤ 2 * uncappedHalfSides b l := qg.1.2
        have h2 : b * (qg.1.1 + 1) ≤ b * (2 * uncappedHalfSides b l) :=
          Nat.mul_le_mul_left b h1
        have h3 : b * (qg.1.1 + 1) = b * qg.1.1 + b := by ring
        have := qg.2.2
        omega⟩ : Fin G))
      (((Finset.univ : Finset (Fin (2 * uncappedHalfSides b l) × Fin b)).filter
        (fun qg => ruleA8Pred b l qg.1 qg.2 q₂ j)) : Set _) := by
    intro ⟨q₁, g₁⟩ _ ⟨q₁', g₁'⟩ _ heq
    have hval := congrArg Fin.val heq
    dsimp only at hval
    have hg1 := g₁.2
    have hg1' := g₁'.2
    have hmod1 : (b * q₁.1 + g₁.1) % b = g₁.1 := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hg1]
    have hmod2 : (b * q₁'.1 + g₁'.1) % b = g₁'.1 := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hg1']
    have hg_eq : g₁.1 = g₁'.1 := by rw [← hmod1, hval, hmod2]
    have hmul_eq : b * q₁.1 = b * q₁'.1 := by omega
    have hq_eq : q₁.1 = q₁'.1 := Nat.eq_of_mul_eq_mul_left hb hmul_eq
    ext
    · exact hq_eq
    · exact hg_eq
  rw [← Finset.card_image_of_injOn hinj, himg]
  exact card_image_Ico_mod_fin hG _ (l - j.1) (le_trans (Nat.sub_le l j.1) hadm.l_le_joints)

theorem add_mod_eq_iff_mod_eq {G a t n : ℕ} (ha : a < G) (ht : t < G) :
    (a + n) % G = t ↔ n % G = (t + G - a) % G := by
  constructor
  · intro h
    have h1 : ((a + n) % G + (G - a) % G) % G = (t % G + (G - a) % G) % G := by
      rw [h, Nat.mod_eq_of_lt ht]
    rw [← Nat.add_mod, ← Nat.add_mod] at h1
    have hlhs : a + n + (G - a) = G + n := by omega
    have hrhs : t + (G - a) = t + G - a := by omega
    rw [hlhs, hrhs, Nat.add_mod_left] at h1
    exact h1
  · intro h
    have h1 : (a % G + n % G) % G = (a % G + (t + G - a) % G) % G := by rw [h]
    rw [← Nat.add_mod, ← Nat.add_mod] at h1
    have hrhs : a + (t + G - a) = G + t := by omega
    rw [hrhs, Nat.add_mod_left, Nat.mod_eq_of_lt ht] at h1
    exact h1

/-- Rule A8 out-degree from `O(c₁, q₁, g)` across all opposite-stage chain vertices `(q₂, j)`
equals `r`. -/
theorem card_ruleA8_out {b l : ℕ} (hadm : AdmissibleUncapped b l)
    (q₁ : Fin (2 * uncappedHalfSides b l)) (g : Fin b) :
    ∑ q₂ : Fin (2 * uncappedHalfSides b l),
      (Finset.univ.filter (fun j : Fin l => ruleA8Pred b l q₁ g q₂ j)).card =
        uncappedDegree b l := by
  have hb : 0 < b := hadm.b_pos
  have hG : 0 < uncappedJoints b l := hadm.joints_pos
  have hM : 0 < 2 * uncappedHalfSides b l := by have := hadm.halfSides_pos; omega
  have hG_mul : uncappedJoints b l = b * (2 * uncappedHalfSides b l) := by
    unfold uncappedJoints; ring
  have ht_lt : b * q₁.1 + g.1 < uncappedJoints b l := by
    have h1 : b * (q₁.1 + 1) ≤ b * (2 * uncappedHalfSides b l) := Nat.mul_le_mul_left b q₁.2
    have h2 : b * (q₁.1 + 1) = b * q₁.1 + b := by ring
    have := g.2
    omega
  have hper_side : ∀ q₂ : Fin (2 * uncappedHalfSides b l),
      (Finset.univ.filter (fun j : Fin l => ruleA8Pred b l q₁ g q₂ j)).card =
        ((Finset.range (b * uncappedDegree b l)).filter
          (fun n => (b * q₂.1 + n) % uncappedJoints b l = b * q₁.1 + g.1)).card := by
    intro q₂
    have ha_lt : b * q₂.1 < uncappedJoints b l := by
      have h1 : b * (q₂.1 + 1) ≤ b * (2 * uncappedHalfSides b l) := Nat.mul_le_mul_left b q₂.2
      have h2 : b * (q₂.1 + 1) = b * q₂.1 + b := by ring
      omega
    let target := (b * q₁.1 + g.1 + uncappedJoints b l - b * q₂.1) % uncappedJoints b l
    have himg : (Finset.univ.filter (fun j : Fin l => ruleA8Pred b l q₁ g q₂ j)).image Fin.val =
        (Finset.range l).filter (fun m =>
          ((Finset.Ico (chainJointOffset l m) (chainJointOffset l (m + 1))).filter
            (fun n => n % uncappedJoints b l = target)).Nonempty) := by
      ext m
      rw [Finset.mem_image, Finset.mem_filter]
      simp only [Finset.mem_range]
      constructor
      · rintro ⟨j, hj, rfl⟩
        rw [Finset.mem_filter] at hj
        refine ⟨j.2, ?_⟩
        rcases hj.2 with ⟨n, hn⟩
        rcases Finset.mem_filter.mp hn with ⟨hn_ico, hmod⟩
        exact ⟨n, Finset.mem_filter.mpr ⟨hn_ico, (add_mod_eq_iff_mod_eq ha_lt ht_lt).mp hmod⟩⟩
      · rintro ⟨hm, n, hn⟩
        rcases Finset.mem_filter.mp hn with ⟨hn_ico, hmod⟩
        refine ⟨⟨m, hm⟩, ?_, rfl⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, ⟨n, Finset.mem_filter.mpr
          ⟨hn_ico, (add_mod_eq_iff_mod_eq ha_lt ht_lt).mpr hmod⟩⟩⟩
    have hcard : (Finset.univ.filter (fun j : Fin l => ruleA8Pred b l q₁ g q₂ j)).card =
        ((Finset.range l).filter (fun m =>
          ((Finset.Ico (chainJointOffset l m) (chainJointOffset l (m + 1))).filter
            (fun n => n % uncappedJoints b l = target)).Nonempty)).card := by
      rw [← Finset.card_image_of_injective _ Fin.val_injective, himg]
    rw [hcard,
      card_blocks_hitting_mod hG (chainJointOffset l) rfl
        (fun m => by simp [chainJointOffset]) l
        (fun m _ => by
          simp only [chainJointOffset]
          have := hadm.l_le_joints
          omega)
        target,
      hadm.chainJointOffset_self]
    congr 1
    ext n
    simp only [Finset.mem_filter, Finset.mem_range]
    exact and_congr_right fun _ => (add_mod_eq_iff_mod_eq ha_lt ht_lt).symm
  rw [Finset.sum_congr rfl (fun q₂ _ => hper_side q₂)]
  have hprod : (∑ q₂ : Fin (2 * uncappedHalfSides b l),
      ((Finset.range (b * uncappedDegree b l)).filter
        (fun n => (b * q₂.1 + n) % uncappedJoints b l = b * q₁.1 + g.1)).card) =
      (((Finset.univ : Finset (Fin (2 * uncappedHalfSides b l))) ×ˢ
          Finset.range (b * uncappedDegree b l)).filter
        (fun qn => (b * qn.1.1 + qn.2) % uncappedJoints b l = b * q₁.1 + g.1)).card := by
    simp only [Finset.card_filter, Finset.sum_product]
  rw [hprod]
  let φ : ℕ → Fin (2 * uncappedHalfSides b l) × ℕ := fun n₁ =>
    (⟨(q₁.1 + 2 * uncappedHalfSides b l - n₁ % (2 * uncappedHalfSides b l)) %
        (2 * uncappedHalfSides b l), Nat.mod_lt _ hM⟩,
     b * n₁ + g.1)
  have heq : (((Finset.univ : Finset (Fin (2 * uncappedHalfSides b l))) ×ˢ
        Finset.range (b * uncappedDegree b l)).filter
      (fun qn => (b * qn.1.1 + qn.2) % uncappedJoints b l = b * q₁.1 + g.1)) =
      (Finset.range (uncappedDegree b l)).image φ := by
    ext ⟨q₂, n⟩
    rw [Finset.mem_filter, Finset.mem_image]
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨hn_lt, hmod⟩
      let n₁ := n / b
      have hn1_lt : n₁ < uncappedDegree b l := by
        apply Nat.div_lt_of_lt_mul; omega
      have hdvd : b ∣ uncappedJoints b l := ⟨2 * uncappedHalfSides b l, hG_mul⟩
      have hnb : n % b = g.1 := by
        have h1 : ((b * q₂.1 + n) % uncappedJoints b l) % b = (b * q₁.1 + g.1) % b := by
          rw [hmod]
        rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mul_add_mod, Nat.mul_add_mod,
          Nat.mod_eq_of_lt g.2] at h1
        exact h1
      have hn_eq : b * n₁ + g.1 = n := by
        have hdiv := Nat.div_add_mod n b
        dsimp [n₁]; omega
      have hq_sum_mod : (q₂.1 + n₁) % (2 * uncappedHalfSides b l) = q₁.1 := by
        let qdiv := (q₂.1 + n₁) / (2 * uncappedHalfSides b l)
        let rem := (q₂.1 + n₁) % (2 * uncappedHalfSides b l)
        have hdivQ : 2 * uncappedHalfSides b l * qdiv + rem = q₂.1 + n₁ :=
          Nat.div_add_mod (q₂.1 + n₁) (2 * uncappedHalfSides b l)
        have hrem_lt : rem < 2 * uncappedHalfSides b l := Nat.mod_lt _ hM
        have hrem_b_lt : b * rem + g.1 < uncappedJoints b l := by
          have h1 : b * (rem + 1) ≤ b * (2 * uncappedHalfSides b l) :=
            Nat.mul_le_mul_left b hrem_lt
          have h2 : b * (rem + 1) = b * rem + b := by ring
          have := g.2
          omega
        have hexpand : b * q₂.1 + n = uncappedJoints b l * qdiv + (b * rem + g.1) := by
          have : b * q₂.1 + n = b * (q₂.1 + n₁) + g.1 := by
            rw [← hn_eq]; ring
          rw [this, ← hdivQ, hG_mul]
          ring
        rw [hexpand, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_b_lt] at hmod
        have hmul_eq : b * rem = b * q₁.1 := by omega
        exact Nat.eq_of_mul_eq_mul_left hb hmul_eq
      have hq2_eq : q₂.1 =
          (q₁.1 + 2 * uncappedHalfSides b l - n₁ % (2 * uncappedHalfSides b l)) %
            (2 * uncappedHalfSides b l) := by
        have hcomm : (n₁ % (2 * uncappedHalfSides b l) + q₂.1) % (2 * uncappedHalfSides b l) =
            q₁.1 := by
          rw [Nat.mod_add_mod, Nat.add_comm]
          exact hq_sum_mod
        have hiff := (add_mod_eq_iff_mod_eq (Nat.mod_lt n₁ hM) q₁.2).mp hcomm
        rw [Nat.mod_eq_of_lt q₂.2] at hiff
        exact hiff
      refine ⟨n₁, hn1_lt, ?_⟩
      dsimp only [φ]
      ext
      · exact hq2_eq.symm
      · exact hn_eq
    · rintro ⟨n₁, hn1_lt, hEq⟩
      have hq2 : q₂.1 =
          (q₁.1 + 2 * uncappedHalfSides b l - n₁ % (2 * uncappedHalfSides b l)) %
            (2 * uncappedHalfSides b l) := (congrArg (fun p => p.1.1) hEq).symm
      have hn : n = b * n₁ + g.1 := (congrArg Prod.snd hEq).symm
      refine ⟨?_, ?_⟩
      · have h1 : b * (n₁ + 1) ≤ b * uncappedDegree b l := Nat.mul_le_mul_left b hn1_lt
        have h2 : b * (n₁ + 1) = b * n₁ + b := by ring
        have := g.2
        omega
      · have hcomm : (n₁ % (2 * uncappedHalfSides b l) + q₂.1) % (2 * uncappedHalfSides b l) =
            q₁.1 := by
          apply (add_mod_eq_iff_mod_eq (Nat.mod_lt n₁ hM) q₁.2).mpr
          rw [Nat.mod_eq_of_lt q₂.2]
          exact hq2
        have hq_sum : (q₂.1 + n₁) % (2 * uncappedHalfSides b l) = q₁.1 := by
          rw [Nat.add_comm, ← Nat.mod_add_mod]
          exact hcomm
        let qdiv := (q₂.1 + n₁) / (2 * uncappedHalfSides b l)
        have hdivQ : 2 * uncappedHalfSides b l * qdiv + q₁.1 = q₂.1 + n₁ := by
          have hd := Nat.div_add_mod (q₂.1 + n₁) (2 * uncappedHalfSides b l)
          rw [hq_sum] at hd
          exact hd
        have hexpand : b * q₂.1 + n = uncappedJoints b l * qdiv + (b * q₁.1 + g.1) := by
          have : b * q₂.1 + n = b * (q₂.1 + n₁) + g.1 := by rw [hn]; ring
          rw [this, ← hdivQ, hG_mul]
          ring
        rw [hexpand, Nat.mul_add_mod, Nat.mod_eq_of_lt ht_lt]
  have hinj : Set.InjOn φ (Finset.range (uncappedDegree b l) : Set ℕ) := by
    intro a _ a' _ hEq
    have hsnd : b * a + g.1 = b * a' + g.1 := congrArg Prod.snd hEq
    exact Nat.eq_of_mul_eq_mul_left hb (by omega)
  rw [heq, Finset.card_image_of_injOn hinj, Finset.card_range]

theorem sum_univ_two_points {α : Type*} [Fintype α] [DecidableEq α] {x y : α} (hxy : x ≠ y)
    (f : α → ℕ) (hz : ∀ z, z ≠ x → z ≠ y → f z = 0) :
    ∑ z : α, f z = f x + f y := by
  rw [← Finset.sum_subset (s₁ := {x, y}) (Finset.subset_univ _)]
  · exact Finset.sum_pair hxy
  · intro z _ hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact hz z hnot.1 hnot.2

/-- Every vertex of `D*(b, l)` has out-degree `r` and in-degree `r`. -/
theorem uncappedDigraph_isRegular {b l : ℕ} (hadm : AdmissibleUncapped b l) :
    (uncappedDigraph b l).IsRegular (uncappedDegree b l) := by
  rintro ⟨c₀, q₀, kv⟩
  have hdeg_add := hadm.deg_eq_add
  have hbk := hadm.b_le_heads
  have hne_q : q₀ ≠ partnerSide q₀ := (partnerSide_ne_self q₀).symm
  cases kv with
  | head h₀ =>
    constructor
    · -- Head out-degree: (k - b) + l + b = r
      rw [ncard_setOf_eq_card_filter, card_filter_uncappedVertex]
      rw [Finset.sum_eq_single c₀
        (fun c _ hc => Finset.sum_eq_zero fun q _ => by
          have hc' : c₀ ≠ c := hc.symm
          simp [uncappedDigraph, uncappedAdj, hc'])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp only [Finset.sum_add_distrib]
      have h1 : (∑ x : Fin (2 * uncappedHalfSides b l),
          (Finset.univ.filter (fun h : Fin (uncappedHeads b l) =>
            (uncappedDigraph b l).Adj (c₀, q₀, .head h₀) (c₀, x, .head h))).card) =
          uncappedHeads b l - b := by
        rw [Finset.sum_eq_single (partnerSide q₀)
          (fun q _ hq => by simp [uncappedDigraph, uncappedAdj, hq])
          (fun h => absurd (Finset.mem_univ _) h)]
        simp only [uncappedDigraph, uncappedAdj, true_and]
        exact card_ruleA6_out hadm h₀
      have h2 : (∑ x : Fin (2 * uncappedHalfSides b l),
          (Finset.univ.filter (fun i : Fin l =>
            (uncappedDigraph b l).Adj (c₀, q₀, .head h₀) (c₀, x, .chain i))).card) = l := by
        rw [Finset.sum_eq_single q₀
          (fun q _ hq => by
            have hq' : q₀ ≠ q := hq.symm
            simp [uncappedDigraph, uncappedAdj, hq'])
          (fun h => absurd (Finset.mem_univ _) h)]
        simp [uncappedDigraph, uncappedAdj]
      have h3 : (∑ x : Fin (2 * uncappedHalfSides b l),
          (Finset.univ.filter (fun g : Fin b =>
            (uncappedDigraph b l).Adj (c₀, q₀, .head h₀) (c₀, x, .joint g))).card) = b := by
        rw [Finset.sum_eq_single q₀
          (fun q _ hq => by
            have hq' : q₀ ≠ q := hq.symm
            simp [uncappedDigraph, uncappedAdj, hq'])
          (fun h => absurd (Finset.mem_univ _) h)]
        simp [uncappedDigraph, uncappedAdj]
      rw [h1, h2, h3]
      omega
    · -- Head in-degree: (k - b) + (l + b) + 0 = r
      rw [ncard_setOf_eq_card_filter, card_filter_uncappedVertex]
      rw [Finset.sum_eq_single c₀
        (fun c _ hc => Finset.sum_eq_zero fun q _ => by
          simp [uncappedDigraph, uncappedAdj, hc])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp only [Finset.sum_add_distrib]
      have h1 : (∑ x : Fin (2 * uncappedHalfSides b l),
          (Finset.univ.filter (fun h : Fin (uncappedHeads b l) =>
            (uncappedDigraph b l).Adj (c₀, x, .head h) (c₀, q₀, .head h₀))).card) =
          uncappedHeads b l - b := by
        rw [Finset.sum_eq_single (partnerSide q₀)
          (fun q _ hq => by
            have hqp : q₀ ≠ partnerSide q := fun e => hq ((partnerSide_eq_iff q q₀).mp e.symm)
            simp [uncappedDigraph, uncappedAdj, hqp])
          (fun h => absurd (Finset.mem_univ _) h)]
        simp only [uncappedDigraph, uncappedAdj, partnerSide_involutive, true_and]
        exact card_ruleA6_in hadm h₀
      have h2 : (∑ x : Fin (2 * uncappedHalfSides b l),
          (Finset.univ.filter (fun i : Fin l =>
            (uncappedDigraph b l).Adj (c₀, x, .chain i) (c₀, q₀, .head h₀))).card) = l + b := by
        rw [sum_univ_two_points hne_q _ (fun q hq1 hq2 => by
          have hqp : q₀ ≠ partnerSide q := fun e => hq2 ((partnerSide_eq_iff q q₀).mp e.symm)
          simp [uncappedDigraph, uncappedAdj, hq1, hqp])]
        have hq0_term : (Finset.univ.filter (fun i : Fin l =>
            (uncappedDigraph b l).Adj (c₀, q₀, .chain i) (c₀, q₀, .head h₀))).card =
            (Finset.univ.filter (fun i : Fin l => ruleA2Pred b l i h₀)).card := by
          simp [uncappedDigraph, uncappedAdj, hne_q]
        have hqp_term : (Finset.univ.filter (fun i : Fin l =>
            (uncappedDigraph b l).Adj (c₀, partnerSide q₀, .chain i) (c₀, q₀, .head h₀))).card =
            (Finset.univ.filter (fun i : Fin l => ¬ruleA3OmitPred b l i h₀)).card := by
          simp [uncappedDigraph, uncappedAdj, partnerSide_ne_self q₀, partnerSide_involutive]
        rw [hq0_term, hqp_term]
        exact card_ruleA2_add_ruleA3_in hadm h₀
      have h3 : (∑ x : Fin (2 * uncappedHalfSides b l),
          (Finset.univ.filter (fun g : Fin b =>
            (uncappedDigraph b l).Adj (c₀, x, .joint g) (c₀, q₀, .head h₀))).card) = 0 := by
        simp [uncappedDigraph, uncappedAdj]
      rw [h1, h2, h3]
      omega
  | chain i₀ =>
    constructor
    · -- Chain out-degree: A2 + A3 + A1 + A4 = r
      rw [ncard_setOf_eq_card_filter, card_filter_uncappedVertex]
      rw [Finset.sum_eq_single c₀
        (fun c _ hc => Finset.sum_eq_zero fun q _ => by
          have hc' : c₀ ≠ c := hc.symm
          simp [uncappedDigraph, uncappedAdj, hc'])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp only [Finset.sum_add_distrib]
      have h1 : (∑ x : Fin (2 * uncappedHalfSides b l),
          (Finset.univ.filter (fun h : Fin (uncappedHeads b l) =>
            (uncappedDigraph b l).Adj (c₀, q₀, .chain i₀) (c₀, x, .head h))).card) =
          (if b ≤ i₀.1 then i₀.1 - b + 1 else 0) +
            (if i₀.1 < b then uncappedHeads b l - (b - 1 - i₀.1) else uncappedHeads b l) := by
        rw [sum_univ_two_points hne_q _ (fun q hq1 hq2 => by
          have hq1' : q₀ ≠ q := hq1.symm
          simp [uncappedDigraph, uncappedAdj, hq1', hq2])]
        have hq0_term : (Finset.univ.filter (fun h : Fin (uncappedHeads b l) =>
            (uncappedDigraph b l).Adj (c₀, q₀, .chain i₀) (c₀, q₀, .head h))).card =
            if b ≤ i₀.1 then i₀.1 - b + 1 else 0 := by
          simp only [uncappedDigraph, uncappedAdj, true_and, hne_q, false_and, or_false]
          exact card_ruleA2_out hadm i₀
        have hqp_term : (Finset.univ.filter (fun h : Fin (uncappedHeads b l) =>
            (uncappedDigraph b l).Adj (c₀, q₀, .chain i₀)
              (c₀, partnerSide q₀, .head h))).card =
            if i₀.1 < b then uncappedHeads b l - (b - 1 - i₀.1) else uncappedHeads b l := by
          simp only [uncappedDigraph, uncappedAdj, hne_q, false_and, true_and, false_or]
          exact card_ruleA3_out hadm i₀
        rw [hq0_term, hqp_term]
      have h2 : (∑ x : Fin (2 * uncappedHalfSides b l),
          (Finset.univ.filter (fun j : Fin l =>
            (uncappedDigraph b l).Adj (c₀, q₀, .chain i₀) (c₀, x, .chain j))).card) =
          l - 1 - i₀.1 := by
        rw [Finset.sum_eq_single q₀
          (fun q _ hq => by
            have hq' : q₀ ≠ q := hq.symm
            simp [uncappedDigraph, uncappedAdj, hq'])
          (fun h => absurd (Finset.mem_univ _) h)]
        simp only [uncappedDigraph, uncappedAdj, true_and]
        exact card_fin_gt i₀
      have h3 : (∑ x : Fin (2 * uncappedHalfSides b l),
          (Finset.univ.filter (fun g : Fin b =>
            (uncappedDigraph b l).Adj (c₀, q₀, .chain i₀) (c₀, x, .joint g))).card) = b := by
        rw [Finset.sum_eq_single q₀
          (fun q _ hq => by
            have hq' : q₀ ≠ q := hq.symm
            simp [uncappedDigraph, uncappedAdj, hq'])
          (fun h => absurd (Finset.mem_univ _) h)]
        simp [uncappedDigraph, uncappedAdj]
      rw [h1, h2, h3]
      have hi_lt := i₀.2
      by_cases hib : i₀.1 < b
      · have hnot : ¬(b ≤ i₀.1) := by omega
        simp only [hib, hnot, ↓reduceIte]
        omega
      · have hge : b ≤ i₀.1 := by omega
        simp only [hib, hge, ↓reduceIte]
        omega
    · -- Chain in-degree: k + i₀ + (l - i₀) = r
      rw [ncard_setOf_eq_card_filter, card_filter_uncappedVertex]
      simp only [Finset.sum_add_distrib]
      have h1 : (∑ c : Fin 2, ∑ q : Fin (2 * uncappedHalfSides b l),
          (Finset.univ.filter (fun h : Fin (uncappedHeads b l) =>
            (uncappedDigraph b l).Adj (c, q, .head h) (c₀, q₀, .chain i₀))).card) =
          uncappedHeads b l := by
        rw [Finset.sum_eq_single c₀
          (fun c _ hc => Finset.sum_eq_zero fun q _ => by
            simp [uncappedDigraph, uncappedAdj, hc])
          (fun h => absurd (Finset.mem_univ _) h)]
        rw [Finset.sum_eq_single q₀
          (fun q _ hq => by simp [uncappedDigraph, uncappedAdj, hq])
          (fun h => absurd (Finset.mem_univ _) h)]
        simp [uncappedDigraph, uncappedAdj]
      have h2 : (∑ c : Fin 2, ∑ q : Fin (2 * uncappedHalfSides b l),
          (Finset.univ.filter (fun i : Fin l =>
            (uncappedDigraph b l).Adj (c, q, .chain i) (c₀, q₀, .chain i₀))).card) = i₀.1 := by
        rw [Finset.sum_eq_single c₀
          (fun c _ hc => Finset.sum_eq_zero fun q _ => by
            simp [uncappedDigraph, uncappedAdj, hc])
          (fun h => absurd (Finset.mem_univ _) h)]
        rw [Finset.sum_eq_single q₀
          (fun q _ hq => by simp [uncappedDigraph, uncappedAdj, hq])
          (fun h => absurd (Finset.mem_univ _) h)]
        simp only [uncappedDigraph, uncappedAdj, true_and]
        exact card_fin_lt i₀
      have h3 : (∑ c : Fin 2, ∑ q : Fin (2 * uncappedHalfSides b l),
          (Finset.univ.filter (fun g : Fin b =>
            (uncappedDigraph b l).Adj (c, q, .joint g) (c₀, q₀, .chain i₀))).card) =
          l - i₀.1 := by
        rw [Finset.sum_eq_single (oppStage c₀)
          (fun c _ hc => Finset.sum_eq_zero fun q _ => by
            have hco : c₀ ≠ oppStage c := fun e => hc ((eq_oppStage_iff c c₀).mp e)
            simp [uncappedDigraph, uncappedAdj, hco])
          (fun h => absurd (Finset.mem_univ _) h)]
        simp only [uncappedDigraph, uncappedAdj, oppStage_involutive, true_and]
        exact card_ruleA8_in hadm q₀ i₀
      rw [h1, h2, h3]
      have := i₀.2
      omega
  | joint g₀ =>
    constructor
    · -- Joint out-degree: 0 + r + 0 = r
      rw [ncard_setOf_eq_card_filter, card_filter_uncappedVertex]
      rw [Finset.sum_eq_single (oppStage c₀)
        (fun c _ hc => Finset.sum_eq_zero fun q _ => by
          simp [uncappedDigraph, uncappedAdj, hc])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp only [Finset.sum_add_distrib]
      have h1 : (∑ q : Fin (2 * uncappedHalfSides b l),
          (Finset.univ.filter (fun h : Fin (uncappedHeads b l) =>
            (uncappedDigraph b l).Adj (c₀, q₀, .joint g₀) (oppStage c₀, q, .head h))).card) =
          0 := by
        simp [uncappedDigraph, uncappedAdj]
      have h2 : (∑ q : Fin (2 * uncappedHalfSides b l),
          (Finset.univ.filter (fun j : Fin l =>
            (uncappedDigraph b l).Adj (c₀, q₀, .joint g₀) (oppStage c₀, q, .chain j))).card) =
          uncappedDegree b l := by
        simp only [uncappedDigraph, uncappedAdj, true_and]
        exact card_ruleA8_out hadm q₀ g₀
      have h3 : (∑ q : Fin (2 * uncappedHalfSides b l),
          (Finset.univ.filter (fun g : Fin b =>
            (uncappedDigraph b l).Adj (c₀, q₀, .joint g₀) (oppStage c₀, q, .joint g))).card) =
          0 := by
        simp [uncappedDigraph, uncappedAdj]
      rw [h1, h2, h3]
      omega
    · -- Joint in-degree: k + l + 0 = r
      rw [ncard_setOf_eq_card_filter, card_filter_uncappedVertex]
      rw [Finset.sum_eq_single c₀
        (fun c _ hc => Finset.sum_eq_zero fun q _ => by
          simp [uncappedDigraph, uncappedAdj, hc])
        (fun h => absurd (Finset.mem_univ _) h)]
      rw [Finset.sum_eq_single q₀
        (fun q _ hq => by simp [uncappedDigraph, uncappedAdj, hq])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp [uncappedDigraph, uncappedAdj]
      omega

/-! ## Section 5: Explicit Cycle Separators and Concrete Sub-`3 - √5` Bounds -/

/-- Closed-form expression for `uncappedBound b l` without unary recursion. -/
theorem uncappedBound_closedForm (b l : ℕ) :
    uncappedBound b l =
      max (max ((l * (l + 1) / (2 * b) - l) + b +
          (((l - b) * (l - b + 1) / 2 + (l * (l + 1) / (2 * b) - l) - 1) /
            (l * (l + 1) / (2 * b) - l)))
        ((l * (l + 1) / (2 * b) - l) + 2 * b))
        (2 * b * ((l + 2 * b - 1) / (2 * b))) := by
  simp only [uncappedBound, uncappedHeads, uncappedDegree, uncappedHeadOwnIn,
    uncappedOwnArcs, triStep_eq_div, uncappedJoints, uncappedHalfSides]

/-- Every vertex of `D*(b, l)` admits a cycle separator of size at most `uncappedBound b l`. -/
theorem uncappedDigraph_hasSeparator {b l : ℕ} (hadm : AdmissibleUncapped b l)
    (v : UncappedVertex b l) :
    (uncappedDigraph b l).HasSeparator v (uncappedBound b l) := by
  rcases v with ⟨c₀, q₀, kv⟩
  have hne_q : q₀ ≠ partnerSide q₀ := (partnerSide_ne_self q₀).symm
  cases kv with
  | chain i₀ =>
    -- W = forward own-chain (j ≥ i₀) ∪ partner chain ∪ partner heads
    -- S = own heads ∪ own joints ∪ partner joints (size ≤ k + 2b)
    let W : Set (UncappedVertex b l) :=
      { x | match x with
            | (c, q, .chain j) => c = c₀ ∧ ((q = q₀ ∧ i₀.1 ≤ j.1) ∨ q = partnerSide q₀)
            | (c, q, .head _) => c = c₀ ∧ q = partnerSide q₀
            | (_, _, .joint _) => False }
    let S₁ : Finset (UncappedVertex b l) :=
      Finset.univ.image (fun h : Fin (uncappedHeads b l) => (c₀, q₀, SideVertex.head h))
    let S₂ : Finset (UncappedVertex b l) :=
      Finset.univ.image (fun g : Fin b => (c₀, q₀, SideVertex.joint g))
    let S₃ : Finset (UncappedVertex b l) :=
      Finset.univ.image (fun g : Fin b => (c₀, partnerSide q₀, SideVertex.joint g))
    refine ⟨W, (S₁ ∪ S₂) ∪ S₃, ?_, ?_, ?_, ?_⟩
    · simp [W]
    · rintro ⟨cw, qw, kw⟩ hw ⟨cx, qx, kx⟩ hwx
      cases kw with
      | chain j =>
        simp only [W, Set.mem_ofPred] at hw
        rcases hw with ⟨rfl, ⟨rfl, hij⟩ | rfl⟩
        · cases kx with
          | chain j' =>
            simp only [uncappedDigraph, uncappedAdj] at hwx
            rcases hwx with ⟨rfl, rfl, hjj'⟩
            left; simp [W]; omega
          | head h' =>
            simp only [uncappedDigraph, uncappedAdj] at hwx
            rcases hwx with ⟨rfl, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩
            · right; simp [S₁]
            · left; simp [W]
          | joint g' =>
            simp only [uncappedDigraph, uncappedAdj] at hwx
            rcases hwx with ⟨rfl, rfl⟩
            right; simp [S₂]
        · cases kx with
          | chain j' =>
            simp only [uncappedDigraph, uncappedAdj] at hwx
            rcases hwx with ⟨rfl, rfl, -⟩
            left; simp [W]
          | head h' =>
            simp only [uncappedDigraph, uncappedAdj] at hwx
            rcases hwx with ⟨rfl, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩
            · left; simp [W]
            · right; rw [partnerSide_involutive]; simp [S₁]
          | joint g' =>
            simp only [uncappedDigraph, uncappedAdj] at hwx
            rcases hwx with ⟨rfl, rfl⟩
            right; simp [S₃]
      | head h =>
        simp only [W, Set.mem_ofPred] at hw
        rcases hw with ⟨rfl, rfl⟩
        cases kx with
        | chain j' =>
          simp only [uncappedDigraph, uncappedAdj] at hwx
          rcases hwx with ⟨rfl, rfl⟩
          left; simp [W]
        | head h' =>
          simp only [uncappedDigraph, uncappedAdj] at hwx
          rcases hwx with ⟨rfl, rfl, -⟩
          right; rw [partnerSide_involutive]; simp [S₁]
        | joint g' =>
          simp only [uncappedDigraph, uncappedAdj] at hwx
          rcases hwx with ⟨rfl, rfl⟩
          right; simp [S₃]
      | joint g =>
        simp [W] at hw
    · rintro ⟨cu, qu, ku⟩ huv huW
      cases ku with
      | chain i' =>
        simp only [uncappedDigraph, uncappedAdj] at huv
        rcases huv with ⟨rfl, rfl, hi'⟩
        simp only [W, Set.mem_ofPred, true_and, hne_q, or_false] at huW
        omega
      | head h' =>
        simp only [uncappedDigraph, uncappedAdj] at huv
        rcases huv with ⟨rfl, rfl⟩
        simp only [W, Set.mem_ofPred] at huW
        exact hne_q huW.2
      | joint g' =>
        simp [W] at huW
    · have hc1 : S₁.card ≤ uncappedHeads b l :=
        le_trans Finset.card_image_le (by simp)
      have hc2 : S₂.card ≤ b :=
        le_trans Finset.card_image_le (by simp)
      have hc3 : S₃.card ≤ b :=
        le_trans Finset.card_image_le (by simp)
      have hcard : ((S₁ ∪ S₂) ∪ S₃).card ≤ uncappedHeads b l + 2 * b := by
        have hu1 := Finset.card_union_le (S₁ ∪ S₂) S₃
        have hu2 := Finset.card_union_le S₁ S₂
        omega
      have hle_max : uncappedHeads b l + 2 * b ≤ uncappedBound b l :=
        le_trans (le_max_right _ _) (le_max_left _ _)
      exact le_trans hcard hle_max
  | head h₀ =>
    -- B_v = own-chain in-neighbours of h₀ via Rule A2
    -- W = (own chain \ B_v) ∪ own heads
    -- S = B_v ∪ partner heads ∪ own joints (size ≤ k + b + ⌈A / k⌉)
    let Bv : Finset (Fin l) := Finset.univ.filter (fun i : Fin l => ruleA2Pred b l i h₀)
    let W : Set (UncappedVertex b l) :=
      { x | match x with
            | (c, q, .chain i) => c = c₀ ∧ q = q₀ ∧ i ∉ Bv
            | (c, q, .head _) => c = c₀ ∧ q = q₀
            | (_, _, .joint _) => False }
    let S₁ : Finset (UncappedVertex b l) :=
      Bv.image (fun i : Fin l => (c₀, q₀, SideVertex.chain i))
    let S₂ : Finset (UncappedVertex b l) :=
      Finset.univ.image (fun h : Fin (uncappedHeads b l) =>
        (c₀, partnerSide q₀, SideVertex.head h))
    let S₃ : Finset (UncappedVertex b l) :=
      Finset.univ.image (fun g : Fin b => (c₀, q₀, SideVertex.joint g))
    refine ⟨W, (S₁ ∪ S₂) ∪ S₃, ?_, ?_, ?_, ?_⟩
    · simp [W]
    · rintro ⟨cw, qw, kw⟩ hw ⟨cx, qx, kx⟩ hwx
      cases kw with
      | chain i =>
        simp only [W, Set.mem_ofPred] at hw
        rcases hw with ⟨rfl, rfl, _⟩
        cases kx with
        | chain j =>
          simp only [uncappedDigraph, uncappedAdj] at hwx
          rcases hwx with ⟨rfl, rfl, -⟩
          by_cases hj : j ∈ Bv
          · right; exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨j, hj, rfl⟩))
          · left; simp [W, hj]
        | head h' =>
          simp only [uncappedDigraph, uncappedAdj] at hwx
          rcases hwx with ⟨rfl, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩
          · left; simp [W]
          · right; simp [S₂]
        | joint g' =>
          simp only [uncappedDigraph, uncappedAdj] at hwx
          rcases hwx with ⟨rfl, rfl⟩
          right; simp [S₃]
      | head h =>
        simp only [W, Set.mem_ofPred] at hw
        rcases hw with ⟨rfl, rfl⟩
        cases kx with
        | chain j =>
          simp only [uncappedDigraph, uncappedAdj] at hwx
          rcases hwx with ⟨rfl, rfl⟩
          by_cases hj : j ∈ Bv
          · right; exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨j, hj, rfl⟩))
          · left; simp [W, hj]
        | head h' =>
          simp only [uncappedDigraph, uncappedAdj] at hwx
          rcases hwx with ⟨rfl, rfl, -⟩
          right; simp [S₂]
        | joint g' =>
          simp only [uncappedDigraph, uncappedAdj] at hwx
          rcases hwx with ⟨rfl, rfl⟩
          right; simp [S₃]
      | joint g =>
        simp [W] at hw
    · rintro ⟨cu, qu, ku⟩ huv huW
      cases ku with
      | chain i =>
        simp only [uncappedDigraph, uncappedAdj] at huv
        simp only [W, Set.mem_ofPred] at huW
        rcases huW with ⟨rfl, rfl, hi_not⟩
        rcases huv with ⟨-, ⟨-, hA2⟩ | ⟨hpart, -⟩⟩
        · exact hi_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA2⟩)
        · exact hne_q hpart
      | head h' =>
        simp only [uncappedDigraph, uncappedAdj] at huv
        simp only [W, Set.mem_ofPred] at huW
        rcases huW with ⟨rfl, rfl⟩
        exact hne_q huv.2.1
      | joint g' =>
        simp [W] at huW
    · have hc1 : S₁.card ≤ uncappedHeadOwnIn b l :=
        le_trans Finset.card_image_le (card_ruleA2_in_le_headOwnIn hadm h₀)
      have hc2 : S₂.card ≤ uncappedHeads b l :=
        le_trans Finset.card_image_le (by simp)
      have hc3 : S₃.card ≤ b :=
        le_trans Finset.card_image_le (by simp)
      have hcard : ((S₁ ∪ S₂) ∪ S₃).card ≤
          uncappedHeads b l + b + uncappedHeadOwnIn b l := by
        have hu1 := Finset.card_union_le (S₁ ∪ S₂) S₃
        have hu2 := Finset.card_union_le S₁ S₂
        omega
      have hle_max : uncappedHeads b l + b + uncappedHeadOwnIn b l ≤ uncappedBound b l :=
        le_trans (le_max_left _ _) (le_max_left _ _)
      exact le_trans hcard hle_max
  | joint g₀ =>
    -- W = { (c₀, q₀, .joint g₀) } ∪ all chains & heads of opposite stage
    -- S = all joints of opposite stage (size ≤ G)
    let W : Set (UncappedVertex b l) :=
      { x | x = (c₀, q₀, SideVertex.joint g₀) ∨
            match x with
            | (c, _, .chain _) => c = oppStage c₀
            | (c, _, .head _) => c = oppStage c₀
            | (_, _, .joint _) => False }
    let S : Finset (UncappedVertex b l) :=
      (Finset.univ : Finset (Fin (2 * uncappedHalfSides b l) × Fin b)).image
        (fun qg => (oppStage c₀, qg.1, SideVertex.joint qg.2))
    refine ⟨W, S, ?_, ?_, ?_, ?_⟩
    · left; rfl
    · rintro ⟨cw, qw, kw⟩ hw ⟨cx, qx, kx⟩ hwx
      rcases hw with hEq | hw2
      · cases hEq
        cases kx with
        | chain j =>
          simp only [uncappedDigraph, uncappedAdj] at hwx
          left; right; exact hwx.1
        | head h' => simp [uncappedDigraph, uncappedAdj] at hwx
        | joint g' => simp [uncappedDigraph, uncappedAdj] at hwx
      · cases kw with
        | chain i =>
          dsimp only at hw2; subst hw2
          cases kx with
          | chain j =>
            simp only [uncappedDigraph, uncappedAdj] at hwx
            left; right; exact hwx.1.symm
          | head h' =>
            simp only [uncappedDigraph, uncappedAdj] at hwx
            left; right; exact hwx.1.symm
          | joint g' =>
            simp only [uncappedDigraph, uncappedAdj] at hwx
            rcases hwx with ⟨rfl, rfl⟩
            right
            exact Finset.mem_image.mpr ⟨(qw, g'), Finset.mem_univ _, rfl⟩
        | head h =>
          dsimp only at hw2; subst hw2
          cases kx with
          | chain j =>
            simp only [uncappedDigraph, uncappedAdj] at hwx
            left; right; exact hwx.1.symm
          | head h' =>
            simp only [uncappedDigraph, uncappedAdj] at hwx
            left; right; exact hwx.1.symm
          | joint g' =>
            simp only [uncappedDigraph, uncappedAdj] at hwx
            rcases hwx with ⟨rfl, rfl⟩
            right
            exact Finset.mem_image.mpr ⟨(qw, g'), Finset.mem_univ _, rfl⟩
        | joint g =>
          exact hw2.elim
    · rintro ⟨cu, qu, ku⟩ huv huW
      cases ku with
      | chain i =>
        simp only [uncappedDigraph, uncappedAdj] at huv
        rcases huv with ⟨rfl, rfl⟩
        rcases huW with hEq | hstage
        · cases hEq
        · exact oppStage_ne_self cu hstage.symm
      | head h' =>
        simp only [uncappedDigraph, uncappedAdj] at huv
        rcases huv with ⟨rfl, rfl⟩
        rcases huW with hEq | hstage
        · cases hEq
        · exact oppStage_ne_self cu hstage.symm
      | joint g' =>
        simp [uncappedDigraph, uncappedAdj] at huv
    · have hcard : S.card ≤ uncappedJoints b l := by
        calc S.card
            ≤ (Finset.univ : Finset (Fin (2 * uncappedHalfSides b l) × Fin b)).card :=
                Finset.card_image_le
          _ = (2 * uncappedHalfSides b l) * b := by simp
          _ = uncappedJoints b l := by unfold uncappedJoints; ring
      exact le_trans hcard (le_max_right _ _)

/-- **Main Parametric Theorem for `D*(b, l)`**: For every admissible integer pair `(b, l)`,
there exists a finite nonempty `uncappedDegree b l`-regular simple digraph with a cycle separator
of size at most `uncappedBound b l` at every vertex. -/
theorem good_uncappedTwoSided {b l : ℕ} (hadm : AdmissibleUncapped b l) :
    Good (uncappedDegree b l) (uncappedBound b l) := by
  have hne : Nonempty (UncappedVertex b l) :=
    ⟨(⟨0, by decide⟩, ⟨0, by have := hadm.halfSides_pos; omega⟩,
      SideVertex.chain ⟨0, hadm.l_pos⟩)⟩
  exact ⟨UncappedVertex b l, inferInstance, hne, uncappedDigraph b l,
    uncappedDigraph_isRegular hadm, uncappedDigraph_hasSeparator hadm⟩

/-- Parametric bound `c_{r(b, l)} ≤ t*(b, l)` for every admissible `(b, l)`. -/
theorem seymourNumber_uncapped_le {b l : ℕ} (hadm : AdmissibleUncapped b l) :
    seymourNumber (uncappedDegree b l) ≤ uncappedBound b l :=
  (good_uncappedTwoSided hadm).seymourNumber_le

/-- All-degree blow-up and matching-deletion bound `c_r ≤ t*(b, l) ⌈r / r(b, l)⌉` from any
admissible pair `(b, l)`. -/
theorem seymourNumber_le_uncapped_mul_ceil {b l : ℕ} (hadm : AdmissibleUncapped b l) (r : ℕ) :
    seymourNumber r ≤
      uncappedBound b l * ((r + uncappedDegree b l - 1) / uncappedDegree b l) := by
  have hr_pos : 0 < uncappedDegree b l := lt_of_lt_of_le hadm.l_pos hadm.l_le_deg
  exact ((good_uncappedTwoSided hadm).mul_ceil hr_pos r).seymourNumber_le

/-! ### Concrete New Finite-Degree Records and All-`r` Sub-`3 - √5` Linear Bounds -/

theorem admissible_4_16 : AdmissibleUncapped 4 16 :=
  ⟨by omega, by omega, by decide, by unfold uncappedHeads uncappedDegree; omega⟩

/-- `c_34 ≤ 27` via `D*(4, 16)` (improving `28`). -/
theorem seymourNumber_34_le : seymourNumber 34 ≤ 27 := by
  have h := seymourNumber_uncapped_le admissible_4_16
  rw [uncappedBound_closedForm] at h
  unfold uncappedDegree at h
  norm_num at h
  exact h

theorem admissible_7_28 : AdmissibleUncapped 7 28 :=
  ⟨by omega, by omega, by decide, by unfold uncappedHeads uncappedDegree; omega⟩

/-- `c_58 ≤ 45` via `D*(7, 28)` (improving `46`). -/
theorem seymourNumber_58_le : seymourNumber 58 ≤ 45 := by
  have h := seymourNumber_uncapped_le admissible_7_28
  rw [uncappedBound_closedForm] at h
  unfold uncappedDegree at h
  norm_num at h
  exact h

theorem admissible_10_44 : AdmissibleUncapped 10 44 :=
  ⟨by omega, by omega, by decide, by unfold uncappedHeads uncappedDegree; omega⟩

/-- `c_99 ≤ 76` via `D*(10, 44)` (improving `78` by two cycles). -/
theorem seymourNumber_99_le : seymourNumber 99 ≤ 76 := by
  have h := seymourNumber_uncapped_le admissible_10_44
  rw [uncappedBound_closedForm] at h
  unfold uncappedDegree at h
  norm_num at h
  exact h

theorem admissible_34_152 : AdmissibleUncapped 34 152 :=
  ⟨by omega, by omega, ⟨342, by decide⟩, by unfold uncappedHeads uncappedDegree; omega⟩

/-- `c_342 ≤ 261` via `D*(34, 152)`: first explicit finite-degree ratio
`261 / 342 = 29 / 38 ≈ 0.7631579 < 3 - √5 ≈ 0.7639320`. -/
theorem seymourNumber_342_le : seymourNumber 342 ≤ 261 := by
  have h := seymourNumber_uncapped_le admissible_34_152
  rw [uncappedBound_closedForm] at h
  unfold uncappedDegree at h
  norm_num at h
  exact h

/-- All-degree sub-`3 - √5` linear bound `38 c_r ≤ 29 r + 9889` (slope `29 / 38 < 3 - √5`). -/
theorem thirtyeight_mul_seymourNumber_le (r : ℕ) :
    38 * seymourNumber r ≤ 29 * r + 9889 := by
  have h := seymourNumber_le_uncapped_mul_ceil admissible_34_152 r
  rw [uncappedBound_closedForm] at h
  unfold uncappedDegree at h
  norm_num at h
  omega

theorem admissible_162018_720080 : AdmissibleUncapped 162018 720080 :=
  ⟨by omega, by omega, ⟨1600180, by norm_num⟩, by unfold uncappedHeads uncappedDegree; norm_num⟩

/-- `c_1600180 ≤ 1219049` via `D*(162018, 720080)` (`t = 2000` in the `(9(9t + 2), 40(9t + 2))`
ray, ratio `1219049 / 1600180 ≈ 0.76181992 < 38091 / 50000 = 0.76182`). -/
theorem seymourNumber_1600180_le : seymourNumber 1600180 ≤ 1219049 := by
  have h := seymourNumber_uncapped_le admissible_162018_720080
  rw [uncappedBound_closedForm] at h
  unfold uncappedDegree at h
  norm_num at h
  exact h

/-- All-degree rational slope bound `50000 c_r ≤ 38091 r + 60952450000`
(`c_r / r ≤ 0.76182 + O(1 / r)`, strictly below `3 - √5 ≈ 0.7639320`). -/
theorem fiftythousand_mul_seymourNumber_le (r : ℕ) :
    50000 * seymourNumber r ≤ 38091 * r + 60952450000 := by
  have h := seymourNumber_le_uncapped_mul_ceil admissible_162018_720080 r
  rw [uncappedBound_closedForm] at h
  unfold uncappedDegree at h
  have hcoeff : max (max (720080 * (720080 + 1) / (2 * 162018) - 720080 + 162018 +
      ((720080 - 162018) * (720080 - 162018 + 1) / 2 +
        (720080 * (720080 + 1) / (2 * 162018) - 720080) - 1) /
        (720080 * (720080 + 1) / (2 * 162018) - 720080))
      (720080 * (720080 + 1) / (2 * 162018) - 720080 + 2 * 162018))
      (2 * 162018 * ((720080 + 2 * 162018 - 1) / (2 * 162018))) = 1219049 := by norm_num
  have hdeg : 720080 * (720080 + 1) / (2 * 162018) = 1600180 := by norm_num
  rw [hcoeff, hdeg] at h
  omega

end TruthMines.OpenlyDisjointCycles
