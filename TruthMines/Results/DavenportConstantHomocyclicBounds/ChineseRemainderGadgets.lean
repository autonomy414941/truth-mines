module

public import TruthMines.Results.DavenportConstantHomocyclicBounds.Defs
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Chinese Remainder Choice Gates, Multiplicity-Exempt Rewiring, and Basis-Reserve Inflation

This module develops the constructive algebraic machinery for homocyclic Davenport constant lower
bounds over composite exponents `n = P * Q` (`1 < P`, `1 < Q`, `Nat.Coprime P Q`):

1. **CRT Idempotent & Split Arithmetic**: `crtIdempotentNat P Q hcop` producing `e ∈ [2, P * Q - 2]`
   with `e ≡ 1 [MOD P]` and `e ≡ 0 [MOD Q]`, the step constant `K = e - 1`, component projections
   `projFirst` / `projSecond`, and the identities `K • (U - V) = V` and `(K + 1) • (U - V) = U` for
   `P`-torsion `U` and `Q`-torsion `V`.
2. **Basis-Reserve Contraction & All-Rank Inflation**: `IsBasisReserveGadget` and
   `admitsZeroSumFree_of_basisReserveGadget`, proving that any zero-sumfree sequence of length
   `(m + 1) * (n - 1) + 1` in `C_n^{m + 1}` containing `n - 2` pure copies of a single basis
   coordinate inflates to a zero-sumfree sequence of length `r * (n - 1) + (r - 1) / m` in `C_n^r`
   for **every** rank `r ≥ 1`.
3. **Multiplicity-Exempt CRT Rewiring (`Sharpened Lemma 3.2`)**: given a zero-sumfree sequence `W`
   of length `s * (n - 1)` over `C_n^s`, `M ≥ 2` specified indices, a permutation `π` of their
   `Q`-components forming `W'`, and an **exempt index `j₀`** satisfying
   `t_* ∉ Σ₀(W') + {0, A_{j₀}}`, constructs a basis-reserve gadget in rank `R = s + 2 * M - 1`
   (strictly saving one rank over the `s + 2 * M` bound of Gao–Geroldinger–Wang–Zeng,
   `arXiv:2611.24775v5` Lemma 3.2).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.DavenportConstantHomocyclicBounds

open scoped BigOperators

/-! ## Section A: Coprime CRT Idempotent and Component Projections -/

/-- Any two coprime integers `P, Q > 1` have product `P * Q ≥ 6`. -/
theorem six_le_mul_of_coprime {P Q : ℕ} (hP : 1 < P) (hQ : 1 < Q) (hcop : Nat.Coprime P Q) :
    6 ≤ P * Q := by
  have hne : P ≠ Q := by
    intro heq
    subst heq
    have h1 : P = 1 := by simpa [Nat.coprime_self] using hcop
    omega
  by_cases hP2 : P = 2
  · subst hP2
    have hQ3 : 3 ≤ Q := by omega
    omega
  · have hP3 : 3 ≤ P := by omega
    have hQ2 : 2 ≤ Q := by omega
    nlinarith

/-- Canonical CRT idempotent `e ∈ [0, P * Q)` satisfying `e ≡ 1 [MOD P]` and `e ≡ 0 [MOD Q]`. -/
def crtIdempotentNat (P Q : ℕ) (hcop : Nat.Coprime P Q) : ℕ :=
  (Nat.chineseRemainder hcop 1 0).val % (P * Q)

theorem crtIdempotentNat_lt {P Q : ℕ} (hP : 1 < P) (hQ : 1 < Q) (hcop : Nat.Coprime P Q) :
    crtIdempotentNat P Q hcop < P * Q := by
  unfold crtIdempotentNat
  refine Nat.mod_lt _ ?_
  have h6 := six_le_mul_of_coprime hP hQ hcop
  omega

theorem crtIdempotentNat_mod_left {P Q : ℕ} (hP : 1 < P) (hcop : Nat.Coprime P Q) :
    crtIdempotentNat P Q hcop % P = 1 := by
  unfold crtIdempotentNat
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_right P Q)]
  have hmod := (Nat.chineseRemainder hcop 1 0).property.1
  change (Nat.chineseRemainder hcop 1 0).val % P = 1 % P at hmod
  rw [hmod, Nat.mod_eq_of_lt hP]

theorem crtIdempotentNat_mod_right {P Q : ℕ} (hcop : Nat.Coprime P Q) :
    crtIdempotentNat P Q hcop % Q = 0 := by
  unfold crtIdempotentNat
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_left Q P)]
  have hmod := (Nat.chineseRemainder hcop 1 0).property.2
  change (Nat.chineseRemainder hcop 1 0).val % Q = 0 % Q at hmod
  simpa using hmod

theorem two_le_crtIdempotentNat {P Q : ℕ} (hP : 1 < P) (hQ : 1 < Q) (hcop : Nat.Coprime P Q) :
    2 ≤ crtIdempotentNat P Q hcop := by
  by_contra hlt
  have hle : crtIdempotentNat P Q hcop ≤ 1 := by omega
  interval_cases hval : crtIdempotentNat P Q hcop
  · have hm := crtIdempotentNat_mod_left hP hcop
    rw [hval, Nat.zero_mod] at hm
    omega
  · have hm := crtIdempotentNat_mod_right hcop
    rw [hval, Nat.mod_eq_of_lt hQ] at hm
    omega

theorem crtIdempotentNat_le_sub_two {P Q : ℕ} (hP : 1 < P) (hQ : 1 < Q)
    (hcop : Nat.Coprime P Q) :
    crtIdempotentNat P Q hcop ≤ P * Q - 2 := by
  have hlt := crtIdempotentNat_lt hP hQ hcop
  have h6 := six_le_mul_of_coprime hP hQ hcop
  by_contra hgt
  have heq : crtIdempotentNat P Q hcop = P * Q - 1 := by omega
  have hdvd : Q ∣ crtIdempotentNat P Q hcop :=
    Nat.dvd_of_mod_eq_zero (crtIdempotentNat_mod_right hcop)
  rcases hdvd with ⟨t, ht⟩
  have hmul : P * Q = Q * t + 1 := by omega
  have hrem : (P * Q) % Q = 1 := by
    rw [hmul, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hQ]
  rw [Nat.mul_mod_left] at hrem
  omega

/-- The step count `K = e - 1 ∈ [1, P * Q - 3]` used in the CRT choice gate (`Lemma 3.1`). -/
def crtStepNat (P Q : ℕ) (hcop : Nat.Coprime P Q) : ℕ :=
  crtIdempotentNat P Q hcop - 1

theorem one_le_crtStepNat {P Q : ℕ} (hP : 1 < P) (hQ : 1 < Q) (hcop : Nat.Coprime P Q) :
    1 ≤ crtStepNat P Q hcop := by
  have h2 := two_le_crtIdempotentNat hP hQ hcop
  unfold crtStepNat
  omega

theorem crtStepNat_lt_pred {P Q : ℕ} (hP : 1 < P) (hQ : 1 < Q) (hcop : Nat.Coprime P Q) :
    crtStepNat P Q hcop < P * Q - 1 := by
  have hle := crtIdempotentNat_le_sub_two hP hQ hcop
  have h6 := six_le_mul_of_coprime hP hQ hcop
  unfold crtStepNat
  omega

theorem dvd_crtStepNat_left {P Q : ℕ} (hP : 1 < P) (hQ : 1 < Q) (hcop : Nat.Coprime P Q) :
    P ∣ crtStepNat P Q hcop := by
  have h2 := two_le_crtIdempotentNat hP hQ hcop
  have hm := crtIdempotentNat_mod_left hP hcop
  have hdiv := Nat.div_add_mod (crtIdempotentNat P Q hcop) P
  rw [hm] at hdiv
  refine ⟨crtIdempotentNat P Q hcop / P, ?_⟩
  unfold crtStepNat
  omega

theorem dvd_crtStepNat_succ_right {P Q : ℕ} (hP : 1 < P) (hQ : 1 < Q) (hcop : Nat.Coprime P Q) :
    Q ∣ (crtStepNat P Q hcop + 1) := by
  have h2 := two_le_crtIdempotentNat hP hQ hcop
  have hEq : crtStepNat P Q hcop + 1 = crtIdempotentNat P Q hcop := by
    unfold crtStepNat; omega
  rw [hEq]
  exact Nat.dvd_of_mod_eq_zero (crtIdempotentNat_mod_right hcop)

/-- Core CRT choice identity (`Lemma 3.1`): for `P`-torsion `U` and `Q`-torsion `V` in any
additive abelian group `A`, `K • (U - V) = V` and `(K + 1) • (U - V) = U`. -/
theorem crt_step_smul_sub {A : Type*} [AddCommGroup A] {P Q : ℕ}
    (hP : 1 < P) (hQ : 1 < Q) (hcop : Nat.Coprime P Q)
    {U V : A} (hU : P • U = 0) (hV : Q • V = 0) :
    crtStepNat P Q hcop • (U - V) = V := by
  rcases dvd_crtStepNat_left hP hQ hcop with ⟨a, ha⟩
  rcases dvd_crtStepNat_succ_right hP hQ hcop with ⟨b, hb⟩
  have hKU : crtStepNat P Q hcop • U = 0 := by
    rw [ha, mul_nsmul, hU, smul_zero]
  have hK1V : (crtStepNat P Q hcop + 1) • V = 0 := by
    rw [hb, mul_nsmul, hV, smul_zero]
  have hKV : -(crtStepNat P Q hcop • V) = V := by
    rw [succ_nsmul] at hK1V
    exact neg_eq_iff_add_eq_zero.mpr hK1V
  rw [smul_sub, hKU, zero_sub, hKV]

theorem crt_step_succ_smul_sub {A : Type*} [AddCommGroup A] {P Q : ℕ}
    (hP : 1 < P) (hQ : 1 < Q) (hcop : Nat.Coprime P Q)
    {U V : A} (hU : P • U = 0) (hV : Q • V = 0) :
    (crtStepNat P Q hcop + 1) • (U - V) = U := by
  rw [succ_nsmul, crt_step_smul_sub hP hQ hcop hU hV, add_sub_cancel]

/-- Projection of a `ZMod (P * Q)`-valued function onto its `P`-torsion (`mod P`) component via
multiplication by `e`. -/
def projFirst {ι : Type*} (P Q : ℕ) (hcop : Nat.Coprime P Q)
    (v : ι → ZMod (P * Q)) : ι → ZMod (P * Q) :=
  fun i => (crtIdempotentNat P Q hcop : ZMod (P * Q)) * v i

/-- Projection of a `ZMod (P * Q)`-valued function onto its `Q`-torsion (`mod Q`) component via
multiplication by `1 - e`. -/
def projSecond {ι : Type*} (P Q : ℕ) (hcop : Nat.Coprime P Q)
    (v : ι → ZMod (P * Q)) : ι → ZMod (P * Q) :=
  fun i => (1 - (crtIdempotentNat P Q hcop : ZMod (P * Q))) * v i

theorem projFirst_add_projSecond {ι : Type*} (P Q : ℕ) (hcop : Nat.Coprime P Q)
    (v : ι → ZMod (P * Q)) :
    projFirst P Q hcop v + projSecond P Q hcop v = v := by
  ext i
  simp only [Pi.add_apply, projFirst, projSecond]
  ring

theorem nsmul_projFirst {ι : Type*} {P Q : ℕ} (hcop : Nat.Coprime P Q)
    (v : ι → ZMod (P * Q)) :
    P • projFirst P Q hcop v = 0 := by
  ext i
  simp only [Pi.smul_apply, Pi.zero_apply, projFirst, nsmul_eq_mul]
  have hdvd : Q ∣ crtIdempotentNat P Q hcop :=
    Nat.dvd_of_mod_eq_zero (crtIdempotentNat_mod_right hcop)
  rcases hdvd with ⟨t, ht⟩
  have hmul : ((P : ZMod (P * Q)) * (crtIdempotentNat P Q hcop : ZMod (P * Q))) = 0 := by
    rw [← Nat.cast_mul, ht, ← mul_assoc, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  rw [← mul_assoc, hmul, zero_mul]

theorem nsmul_projSecond {ι : Type*} {P Q : ℕ} (hP : 1 < P) (hQ : 1 < Q)
    (hcop : Nat.Coprime P Q) (v : ι → ZMod (P * Q)) :
    Q • projSecond P Q hcop v = 0 := by
  ext i
  simp only [Pi.smul_apply, Pi.zero_apply, projSecond, nsmul_eq_mul]
  have h2 := two_le_crtIdempotentNat hP hQ hcop
  rcases dvd_crtStepNat_left hP hQ hcop with ⟨t, ht⟩
  have he : (crtIdempotentNat P Q hcop : ZMod (P * Q)) =
      (crtStepNat P Q hcop : ZMod (P * Q)) + 1 := by
    have hnat : crtIdempotentNat P Q hcop = crtStepNat P Q hcop + 1 := by
      unfold crtStepNat; omega
    rw [hnat]
    push_cast
    rfl
  have hzero : (Q : ZMod (P * Q)) * (1 - (crtIdempotentNat P Q hcop : ZMod (P * Q))) = 0 := by
    rw [he]
    have hsub : (1 : ZMod (P * Q)) - ((crtStepNat P Q hcop : ZMod (P * Q)) + 1) =
        -(crtStepNat P Q hcop : ZMod (P * Q)) := by ring
    have hqp : Q * (P * t) = (P * Q) * t := by ring
    rw [hsub, mul_neg, ← Nat.cast_mul, ht, hqp, Nat.cast_mul, ZMod.natCast_self,
      zero_mul, neg_zero]
  rw [← mul_assoc, hzero, zero_mul]

/-! ## Section B: Basis-Reserve Contraction and Iterated All-Rank Inflation -/

/-- A **basis-reserve gadget** of step rank `m` and exponent `n` is a sequence `Pseq` of length
`m * (n - 1) + 2` over `HomocyclicGroup n m × ZMod n` whose concatenation with `n - 2` pure copies
of `(0, 1)` is zero-sumfree (of total length `(m + 1) * (n - 1) + 1` in rank `R = m + 1`). -/
def IsBasisReserveGadget {n m : ℕ}
    (Pseq : IndexedSeq (HomocyclicGroup n m × ZMod n) (m * (n - 1) + 2)) : Prop :=
  IsZeroSumFree
    (Fin.addCases Pseq (fun _ : Fin (n - 2) => ((0 : HomocyclicGroup n m), (1 : ZMod n))))

/-- **Basis-Reserve Contraction Lemma**: In any basis-reserve gadget `Pseq` (`2 ≤ n`), every
nonempty index subset `I` whose first projection sums to `0 ∈ HomocyclicGroup n m` has second
projection equal to `1 ∈ ZMod n`. -/
theorem subseqSum_snd_eq_one_of_fst_eq_zero {n m : ℕ} (hn : 2 ≤ n)
    {Pseq : IndexedSeq (HomocyclicGroup n m × ZMod n) (m * (n - 1) + 2)}
    (hPseq : IsBasisReserveGadget Pseq)
    {I : Finset (Fin (m * (n - 1) + 2))} (hI : I.Nonempty)
    (hfst : (subseqSum Pseq I).1 = 0) :
    (subseqSum Pseq I).2 = (1 : ZMod n) := by
  have : NeZero n := ⟨by omega⟩
  let Sfull : IndexedSeq (HomocyclicGroup n m × ZMod n) ((m * (n - 1) + 2) + (n - 2)) :=
    Fin.addCases Pseq (fun _ : Fin (n - 2) => ((0 : HomocyclicGroup n m), (1 : ZMod n)))
  let c : ZMod n := (subseqSum Pseq I).2
  change c = 1
  have hc_ne_zero : c ≠ 0 := by
    intro hc0
    let Ifull : Finset (Fin ((m * (n - 1) + 2) + (n - 2))) :=
      I.map ⟨Fin.castAdd (n - 2), Fin.castAdd_injective _ _⟩
    have hsum : subseqSum Sfull Ifull = 0 := by
      have hEq : subseqSum Sfull Ifull = subseqSum Pseq I := by
        simp [Ifull, subseqSum, Sfull]
      rw [hEq]
      exact Prod.ext hfst hc0
    exact hPseq Ifull hI.map hsum
  have hc_lt : c.val < n := ZMod.val_lt c
  have hc_pos : 0 < c.val := by
    by_contra h0
    have hval0 : c.val = 0 := by omega
    exact hc_ne_zero ((ZMod.val_eq_zero c).mp hval0)
  have hc_le_one : c.val ≤ 1 := by
    by_contra hgt
    have hge2 : 2 ≤ c.val := by omega
    let k : ℕ := n - c.val
    have hk_le : k ≤ n - 2 := by omega
    let JR : Finset (Fin (n - 2)) := Finset.univ.filter (fun j : Fin (n - 2) => j.val < k)
    have hJR_card : JR.card = k := by
      let embJR : Fin k ↪ Fin (n - 2) :=
        ⟨fun i : Fin k => ⟨i.val, by omega⟩, fun _ _ h => Fin.ext (congrArg (Fin.val : Fin (n - 2) → ℕ) h)⟩
      have hEq : JR = Finset.map embJR Finset.univ := by
        ext j
        simp only [JR, embJR, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · intro hj
          exact ⟨⟨j.val, hj⟩, rfl⟩
        · rintro ⟨i, rfl⟩
          exact i.isLt
      rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    let IL : Finset (Fin ((m * (n - 1) + 2) + (n - 2))) :=
      I.map ⟨Fin.castAdd (n - 2), Fin.castAdd_injective _ _⟩
    let IR : Finset (Fin ((m * (n - 1) + 2) + (n - 2))) :=
      JR.map ⟨Fin.natAdd (m * (n - 1) + 2), Fin.natAdd_injective _ _⟩
    have hdisj : Disjoint IL IR := by
      rw [Finset.disjoint_left]
      intro x hxL hxR
      simp only [IL, IR, Finset.mem_map] at hxL hxR
      rcases hxL with ⟨i, _, rfl⟩
      rcases hxR with ⟨j, _, heq⟩
      have hv := congrArg Fin.val heq
      change (m * (n - 1) + 2) + j.val = i.val at hv
      have hi_lt := i.isLt
      omega
    have hsum : subseqSum Sfull (IL ∪ IR) = 0 := by
      rw [subseqSum_union_disjoint Sfull hdisj]
      have hL : subseqSum Sfull IL = ((0 : HomocyclicGroup n m), c) := by
        have hEq : subseqSum Sfull IL = subseqSum Pseq I := by
          simp [IL, subseqSum, Sfull]
        rw [hEq]
        exact Prod.ext hfst rfl
      have hR : subseqSum Sfull IR = ((0 : HomocyclicGroup n m), (k : ZMod n)) := by
        have hEq : subseqSum Sfull IR =
            ∑ _x ∈ JR, ((0 : HomocyclicGroup n m), (1 : ZMod n)) := by
          simp [IR, subseqSum, Sfull]
        rw [hEq, Finset.sum_const, hJR_card]
        refine Prod.ext ?_ ?_
        · ext idx; simp [Prod.smul_mk]
        · change k • (1 : ZMod n) = (k : ZMod n)
          rw [nsmul_eq_mul, mul_one]
      rw [hL, hR]
      ext idx
      · simp
      · simp only [Prod.snd_add, Prod.snd_zero]
        have hcast : (c.val : ZMod n) + (k : ZMod n) = ((c.val + k : ℕ) : ZMod n) := by
          push_cast; rfl
        have hck : c.val + k = n := by omega
        rw [ZMod.natCast_zmod_val c] at hcast
        rw [hcast, hck, ZMod.natCast_self]
    exact hPseq (IL ∪ IR) (hI.map.mono Finset.subset_union_left) hsum
  have hc_val_one : c.val = 1 := by omega
  have hcast1 : (c.val : ZMod n) = (1 : ZMod n) := by
    rw [hc_val_one]
    simp
  simpa [ZMod.natCast_zmod_val] using hcast1

/-- Pointwise `ZMod n`-scalar multiplication on `HomocyclicGroup n t`. -/
def zmodScale {n t : ℕ} (c : ZMod n) (v : HomocyclicGroup n t) : HomocyclicGroup n t :=
  fun idx => c * v idx

theorem zmodScale_sum {n t : ℕ} {α : Type*} (s : Finset α) (f : α → ZMod n)
    (v : HomocyclicGroup n t) :
    (∑ x ∈ s, zmodScale (f x) v) = zmodScale (∑ x ∈ s, f x) v := by
  classical
  refine Finset.induction_on s ?_ ?_
  · ext idx; simp [zmodScale]
  · intro a u ha ih
    ext idx
    simp [Finset.sum_insert ha, ih, zmodScale, add_mul]

/-- Replacing the final term of a zero-sumfree sequence `A` of length `len + 1` over `C_n^t` by a
basis-reserve gadget `Pseq` of step rank `m` produces a sequence of length
`len + (m * (n - 1) + 2)` over `C_n^t × C_n^m`. -/
def inflateOneTerm {n t m len : ℕ}
    (A : IndexedSeq (HomocyclicGroup n t) (len + 1))
    (Pseq : IndexedSeq (HomocyclicGroup n m × ZMod n) (m * (n - 1) + 2)) :
    IndexedSeq (HomocyclicGroup n t × HomocyclicGroup n m) (len + (m * (n - 1) + 2)) :=
  Fin.addCases
    (fun i : Fin len => (A (Fin.castSucc i), 0))
    (fun j : Fin (m * (n - 1) + 2) => (zmodScale (Pseq j).2 (A (Fin.last len)), (Pseq j).1))

theorem isZeroSumFree_inflateOneTerm {n t m len : ℕ} (hn : 2 ≤ n)
    {A : IndexedSeq (HomocyclicGroup n t) (len + 1)} (hA : IsZeroSumFree A)
    {Pseq : IndexedSeq (HomocyclicGroup n m × ZMod n) (m * (n - 1) + 2)}
    (hPseq : IsBasisReserveGadget Pseq) :
    IsZeroSumFree (inflateOneTerm A Pseq) := by
  intro I hI hsum
  let IL : Finset (Fin len) := Finset.univ.filter (fun i => Fin.castAdd (m * (n - 1) + 2) i ∈ I)
  let IR : Finset (Fin (m * (n - 1) + 2)) := Finset.univ.filter (fun j => Fin.natAdd len j ∈ I)
  have hsplit := sum_fin_add_filter (inflateOneTerm A Pseq) I
  change subseqSum (inflateOneTerm A Pseq) I =
    (∑ i ∈ IL, inflateOneTerm A Pseq (Fin.castAdd (m * (n - 1) + 2) i)) +
    (∑ j ∈ IR, inflateOneTerm A Pseq (Fin.natAdd len j)) at hsplit
  rw [hsum] at hsplit
  have hfst_sum : ∀ {α : Type} {G H : Type} [AddCommMonoid G] [AddCommMonoid H]
      (u : Finset α) (g : α → G × H), (∑ x ∈ u, g x).1 = ∑ x ∈ u, (g x).1 := by
    intro α G H _ _ u g
    classical
    refine Finset.induction_on u (by simp) fun a s ha ih => ?_
    simp [Finset.sum_insert ha, ih]
  have hsnd_sum : ∀ {α : Type} {G H : Type} [AddCommMonoid G] [AddCommMonoid H]
      (u : Finset α) (g : α → G × H), (∑ x ∈ u, g x).2 = ∑ x ∈ u, (g x).2 := by
    intro α G H _ _ u g
    classical
    refine Finset.induction_on u (by simp) fun a s ha ih => ?_
    simp [Finset.sum_insert ha, ih]
  have hsndP : (subseqSum Pseq IR).1 = 0 := by
    have h2 := congrArg Prod.snd hsplit.symm
    rw [Prod.snd_add, hsnd_sum, hsnd_sum, Prod.snd_zero] at h2
    simp only [inflateOneTerm, Fin.addCases_left, Fin.addCases_right, Finset.sum_const_zero,
      zero_add] at h2
    rw [subseqSum, hfst_sum IR Pseq]
    exact h2
  have hfstA :
      (∑ i ∈ IL, A (Fin.castSucc i)) + (∑ j ∈ IR, zmodScale (Pseq j).2 (A (Fin.last len))) = 0 := by
    have h1 := congrArg Prod.fst hsplit.symm
    rw [Prod.fst_add, hfst_sum, hfst_sum, Prod.fst_zero] at h1
    simpa [inflateOneTerm] using h1
  by_cases hIR : IR.Nonempty
  · have hsnd1 : (subseqSum Pseq IR).2 = (1 : ZMod n) :=
      subseqSum_snd_eq_one_of_fst_eq_zero hn hPseq hIR hsndP
    have hscale :
        (∑ j ∈ IR, zmodScale (Pseq j).2 (A (Fin.last len))) = A (Fin.last len) := by
      rw [zmodScale_sum]
      have h2eq : (∑ j ∈ IR, (Pseq j).2) = (subseqSum Pseq IR).2 := by
        rw [subseqSum, hsnd_sum]
      rw [h2eq, hsnd1]
      ext idx
      simp [zmodScale]
    rw [hscale] at hfstA
    let IA : Finset (Fin (len + 1)) :=
      insert (Fin.last len) (IL.map ⟨Fin.castSucc, Fin.castSucc_injective len⟩)
    have hnotmem : Fin.last len ∉ IL.map ⟨Fin.castSucc, Fin.castSucc_injective len⟩ := by
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
      intro i _ heq
      exact Fin.castSucc_ne_last i heq
    have hsumA : subseqSum A IA = 0 := by
      simp only [IA, subseqSum, Finset.sum_insert hnotmem, Finset.sum_map,
        Function.Embedding.coeFn_mk]
      rw [add_comm]
      exact hfstA
    exact hA IA (Finset.insert_nonempty _ _) hsumA
  · have hIR_empty : IR = ∅ := Finset.not_nonempty_iff_eq_empty.mp hIR
    rw [hIR_empty, Finset.sum_empty, add_zero] at hfstA
    have hIL : IL.Nonempty := by
      rcases hI with ⟨x, hx⟩
      revert hx
      refine Fin.addCases (fun i hxi => ?_) (fun j hxj => ?_) x
      · exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩⟩
      · exfalso
        have hmem : j ∈ IR := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj⟩
        rw [hIR_empty] at hmem
        exact Finset.notMem_empty j hmem
    let IA : Finset (Fin (len + 1)) := IL.map ⟨Fin.castSucc, Fin.castSucc_injective len⟩
    have hsumA : subseqSum A IA = 0 := by
      simpa [IA, subseqSum] using hfstA
    exact hA IA hIL.map hsumA

/-- Iterated inflation along `q` copies of a basis-reserve gadget of step rank `m`. -/
theorem admitsZeroSumFree_iterated_inflation {n m : ℕ} (hn : 2 ≤ n)
    {Pseq : IndexedSeq (HomocyclicGroup n m × ZMod n) (m * (n - 1) + 2)}
    (hPseq : IsBasisReserveGadget Pseq) :
    ∀ q : ℕ, AdmitsZeroSumFreeOfLength
      (HomocyclicGroup n (1 + q * m)) ((1 + q * m) * (n - 1) + q)
  | 0 => by
      have h0 : 1 + 0 * m = 1 := by simp
      rw [h0]
      simpa using admitsZeroSumFree_homocyclic_classical (by omega : 1 ≤ n) 1
  | q + 1 => by
      rcases admitsZeroSumFree_iterated_inflation hn hPseq q with ⟨A, hA⟩
      have hlen_pos : 1 ≤ (1 + q * m) * (n - 1) + q := by
        have h1 : 1 ≤ n - 1 := by omega
        have h2 : 1 ≤ 1 + q * m := by omega
        nlinarith
      let len : ℕ := (1 + q * m) * (n - 1) + q - 1
      have hlen_eq : len + 1 = (1 + q * m) * (n - 1) + q := by omega
      let Acast : IndexedSeq (HomocyclicGroup n (1 + q * m)) (len + 1) :=
        fun i => A (Fin.cast hlen_eq i)
      have hAcast : IsZeroSumFree Acast :=
        isZeroSumFree_comp_injective hA (Fin.cast_injective hlen_eq)
      have hinfl : AdmitsZeroSumFreeOfLength
          (HomocyclicGroup n (1 + q * m) × HomocyclicGroup n m)
          (len + (m * (n - 1) + 2)) :=
        ⟨inflateOneTerm Acast Pseq, isZeroSumFree_inflateOneTerm hn hAcast hPseq⟩
      have hcomb : AdmitsZeroSumFreeOfLength
          (HomocyclicGroup n ((1 + q * m) + m))
          (len + (m * (n - 1) + 2)) :=
        admitsZeroSumFree_of_addEquiv (homocyclicSplitEquiv n (1 + q * m) m).symm hinfl
      have hrk : (1 + q * m) + m = 1 + (q + 1) * m := by ring
      have hln : len + (m * (n - 1) + 2) = (1 + (q + 1) * m) * (n - 1) + (q + 1) := by
        have : (1 + (q + 1) * m) * (n - 1) = (1 + q * m) * (n - 1) + m * (n - 1) := by ring
        omega
      rw [hrk, hln] at hcomb
      exact hcomb

/-- **All-Rank Inflation Theorem**: Given a basis-reserve gadget `Pseq` of step rank `m ≥ 1` and
exponent `n ≥ 2`, `HomocyclicGroup n r` admits a zero-sumfree sequence of length
`r * (n - 1) + (r - 1) / m` for every rank `r ≥ 1`. -/
theorem admitsZeroSumFree_of_basisReserveGadget {n m : ℕ} (hn : 2 ≤ n) (_hm : 1 ≤ m)
    {Pseq : IndexedSeq (HomocyclicGroup n m × ZMod n) (m * (n - 1) + 2)}
    (hPseq : IsBasisReserveGadget Pseq) {r : ℕ} (hr : 1 ≤ r) :
    AdmitsZeroSumFreeOfLength (HomocyclicGroup n r) (r * (n - 1) + (r - 1) / m) := by
  let q : ℕ := (r - 1) / m
  let s : ℕ := (r - 1) % m
  have hmain := admitsZeroSumFree_iterated_inflation hn hPseq q
  have hrem := admitsZeroSumFree_homocyclic_classical (by omega : 1 ≤ n) s
  have hsum := admitsZeroSumFree_homocyclic_add hmain hrem
  have hdiv := Nat.div_add_mod (r - 1) m
  have hrk : (1 + q * m) + s = r := by
    dsimp [q, s]
    have hqm : m * ((r - 1) / m) = ((r - 1) / m) * m := mul_comm m _
    omega
  have hln : ((1 + q * m) * (n - 1) + q) + s * (n - 1) = r * (n - 1) + q := by
    have : ((1 + q * m) * (n - 1) + q) + s * (n - 1) = ((1 + q * m) + s) * (n - 1) + q := by
      ring
    rw [this, hrk]
  rw [hrk, hln] at hsum
  exact hsum

/-! ## Section C: Multiplicity-Exempt CRT Rewiring (`Sharpened Lemma 3.2`) -/

section MultiplicityExemptRewiring

/-- Cardinality of `{u : Fin B | u.val < K}` when `K ≤ B`. -/
theorem card_fin_filter_lt {B K : ℕ} (hKB : K ≤ B) :
    (Finset.univ.filter (fun u : Fin B => u.val < K)).card = K := by
  have hEq : Finset.univ.filter (fun u : Fin B => u.val < K) =
      Finset.map ⟨fun i : Fin K => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hKB⟩,
        fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩ Finset.univ := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hu
      exact ⟨⟨u.val, hu⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact i.isLt
  rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Helper arithmetic for a single CRT choice gate at `z = 0`. -/
theorem gate_balance_at_zero {A : Type*} [AddCommGroup A] {n K : ℕ}
    (hn : 6 ≤ n) (hK : K < n - 1) (D : A)
    {x : ℕ} (hx : x ≤ 1) (J : Finset (Fin (n - 1)))
    (hmod : (x : ZMod n) + (J.card : ZMod n) = 0) :
    (x = 0 ∧ J = ∅) ∨ (x = 1 ∧ J = Finset.univ) ∧
      x • (K • D) - (J.filter (fun u => u.val < K)).card • D = 0 := by
  have : NeZero n := ⟨by omega⟩
  have hJ_le : J.card ≤ n - 1 := by simpa using Finset.card_le_univ J
  have hcast : ((x + J.card : ℕ) : ZMod n) = 0 := by
    push_cast
    exact hmod
  have hdiv : n ∣ (x + J.card) := (ZMod.natCast_eq_zero_iff (x + J.card) n).mp hcast
  by_cases hsum0 : x + J.card = 0
  · left
    have hx0 : x = 0 := by omega
    have hJ0 : J.card = 0 := by omega
    exact ⟨hx0, Finset.card_eq_zero.mp hJ0⟩
  · right
    have hge : n ≤ x + J.card := Nat.le_of_dvd (by omega) hdiv
    have hx1 : x = 1 := by omega
    have hJfull_card : J.card = Fintype.card (Fin (n - 1)) := by simp; omega
    have hJuniv : J = Finset.univ := Finset.eq_univ_of_card J hJfull_card
    refine ⟨⟨hx1, hJuniv⟩, ?_⟩
    rw [hx1, one_smul, hJuniv, card_fin_filter_lt (Nat.le_of_lt hK), sub_self]

/-- Helper arithmetic for a single CRT choice gate at `z = 1`. -/
theorem gate_balance_at_one {A : Type*} [AddCommGroup A] {P Q : ℕ}
    (hP : 1 < P) (hQ : 1 < Q) (hcop : Nat.Coprime P Q)
    {U V : A} (hU : P • U = 0) (hV : Q • V = 0)
    {x : ℕ} (hx : x ≤ 1) (J : Finset (Fin (P * Q - 1)))
    (hmod : (1 : ZMod (P * Q)) + (x : ZMod (P * Q)) + (J.card : ZMod (P * Q)) = 0) :
    (x = 0 ∧
      (1 + x) • (crtStepNat P Q hcop • (U - V)) -
        (J.filter (fun u => u.val < crtStepNat P Q hcop)).card • (U - V) = 0) ∨
    (x = 1 ∧
      ((1 + x) • (crtStepNat P Q hcop • (U - V)) -
        (J.filter (fun u => u.val < crtStepNat P Q hcop)).card • (U - V) = U ∨
       (1 + x) • (crtStepNat P Q hcop • (U - V)) -
        (J.filter (fun u => u.val < crtStepNat P Q hcop)).card • (U - V) = V)) := by
  let n : ℕ := P * Q
  let K : ℕ := crtStepNat P Q hcop
  have hn : 6 ≤ n := six_le_mul_of_coprime hP hQ hcop
  have hK_pos : 1 ≤ K := one_le_crtStepNat hP hQ hcop
  have hK_lt : K < n - 1 := crtStepNat_lt_pred hP hQ hcop
  have : NeZero n := ⟨by omega⟩
  have hJ_le : J.card ≤ n - 1 := by simpa using Finset.card_le_univ J
  have hcast : ((1 + x + J.card : ℕ) : ZMod n) = 0 := by
    push_cast
    exact hmod
  have hdiv : n ∣ (1 + x + J.card) := (ZMod.natCast_eq_zero_iff (1 + x + J.card) n).mp hcast
  have hn_sub : (n - 1) + 1 = n := Nat.sub_add_cancel (by linarith : 1 ≤ n)
  have htot : 1 + x + J.card = n := by
    rcases hdiv with ⟨q, hq⟩
    have hq_pos : 1 ≤ q := by
      by_contra hq0
      have h0 : q = 0 := by omega
      rw [h0, Nat.mul_zero] at hq
      omega
    have hq_lt : q < 2 := by
      by_contra hq2
      have hge2 : 2 ≤ q := by omega
      nlinarith
    have hq1 : q = 1 := by omega
    rw [hq1, Nat.mul_one] at hq
    exact hq
  interval_cases x
  · left
    have hJfull : J = Finset.univ := by
      apply Finset.eq_univ_of_card
      simp only [Fintype.card_fin]
      change J.card = n - 1
      linarith
    refine ⟨rfl, ?_⟩
    rw [Nat.add_zero, one_smul, hJfull, card_fin_filter_lt (Nat.le_of_lt hK_lt), sub_self]
  · right
    refine ⟨rfl, ?_⟩
    have hJcard : J.card = n - 2 := by omega
    have hcompl_card : (Finset.univ \ J).card = 1 := by
      rw [Finset.card_sdiff]
      have hinter : J ∩ Finset.univ = J := Finset.inter_univ J
      rw [hinter, hJcard]
      dsimp [n] at hn ⊢
      simp; omega
    rcases Finset.card_eq_one.mp hcompl_card with ⟨u₀, hu₀⟩
    have hu₀_not : u₀ ∉ J := by
      have hmem : u₀ ∈ Finset.univ \ J := by rw [hu₀]; exact Finset.mem_singleton_self u₀
      exact (Finset.mem_sdiff.mp hmem).2
    have hJerase : J = Finset.univ.erase u₀ := by
      ext u
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · intro hu hEq
        subst hEq
        exact hu₀_not hu
      · intro hne
        by_contra hnotJ
        have hmem : u ∈ Finset.univ \ J := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hnotJ⟩
        rw [hu₀, Finset.mem_singleton] at hmem
        exact hne hmem
    by_cases huK : u₀.val < K
    · left
      have hfilt : J.filter (fun u => u.val < K) =
          (Finset.univ.filter (fun u : Fin (n - 1) => u.val < K)).erase u₀ := by
        rw [hJerase]
        ext u
        simp [Finset.mem_erase]
      have hu_mem : u₀ ∈ Finset.univ.filter (fun u : Fin (n - 1) => u.val < K) := by
        simp [huK]
      have hfcard : (J.filter (fun u => u.val < K)).card = K - 1 := by
        rw [hfilt, Finset.card_erase_of_mem hu_mem, card_fin_filter_lt (Nat.le_of_lt hK_lt)]
      change (1 + 1) • (K • (U - V)) - (J.filter (fun u => u.val < K)).card • (U - V) = U
      rw [hfcard, two_nsmul]
      have hsplitK : K • (U - V) + K • (U - V) =
          (K + 1) • (U - V) + (K - 1) • (U - V) := by
        rw [← add_nsmul, ← add_nsmul]
        congr 1
        omega
      rw [hsplitK, add_sub_cancel_right]
      exact crt_step_succ_smul_sub hP hQ hcop hU hV
    · right
      have hfilt : J.filter (fun u => u.val < K) =
          Finset.univ.filter (fun u : Fin (n - 1) => u.val < K) := by
        rw [hJerase]
        ext u
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
        constructor
        · exact fun h => h.2
        · intro hlt
          refine ⟨?_, hlt⟩
          intro hEq
          subst hEq
          exact huK hlt
      have hfcard : (J.filter (fun u => u.val < K)).card = K := by
        rw [hfilt, card_fin_filter_lt (Nat.le_of_lt hK_lt)]
      change (1 + 1) • (K • (U - V)) - (J.filter (fun u => u.val < K)).card • (U - V) = V
      rw [hfcard, two_nsmul, add_sub_cancel_right]
      exact crt_step_smul_sub hP hQ hcop hU hV

/-- Multiplicity-cap arithmetic on a protected coordinate `f_r` at `z = 1`. -/
theorem cap_coord_multiplicity_bound {n : ℕ} (hn : 6 ≤ n) (eZ : ZMod n)
    {bP bQ cMod pureCnt : ℕ} (hbP : bP ≤ 1) (hbQ : bQ ≤ 1) (hcMod : cMod ≤ 1)
    (hpure : pureCnt ≤ n - 2)
    (hmod : (bP : ZMod n) * eZ + (bQ : ZMod n) * (1 - eZ) +
      ((cMod + pureCnt : ℕ) : ZMod n) = 0) :
    cMod ≤ bP + bQ ∧ bP + bQ - cMod ≤ 1 := by
  have : NeZero n := ⟨by omega⟩
  interval_cases bP <;> interval_cases bQ
  · simp only [Nat.cast_zero, zero_mul, add_zero, zero_add] at hmod
    have hdiv : n ∣ (cMod + pureCnt) :=
      (ZMod.natCast_eq_zero_iff (cMod + pureCnt) n).mp hmod
    have hzero : cMod + pureCnt = 0 := by
      by_contra hpos
      have hge : n ≤ cMod + pureCnt := Nat.le_of_dvd (by omega) hdiv
      omega
    omega
  · omega
  · omega
  · simp only [Nat.cast_one] at hmod
    have h1 : (1 : ZMod n) * eZ + (1 : ZMod n) * (1 - eZ) +
        ((cMod + pureCnt : ℕ) : ZMod n) = ((1 + cMod + pureCnt : ℕ) : ZMod n) := by
      push_cast
      ring
    rw [h1] at hmod
    have hdiv : n ∣ (1 + cMod + pureCnt) :=
      (ZMod.natCast_eq_zero_iff (1 + cMod + pureCnt) n).mp hmod
    have hge : n ≤ 1 + cMod + pureCnt := Nat.le_of_dvd (by omega) hdiv
    omega

/-- The CRT-rewired term `A_i = (X_i)_P + (X_{π i})_Q`. -/
def rewiredTerm {P Q s M : ℕ} (hcop : Nat.Coprime P Q)
    (X : IndexedSeq (HomocyclicGroup (P * Q) s) M) (π : Equiv.Perm (Fin M)) (i : Fin M) :
    HomocyclicGroup (P * Q) s :=
  projFirst P Q hcop (X i) + projSecond P Q hcop (X (π i))

/-- The CRT-rewired sequence `W' = W_unspec ++ A`. -/
def rewiredSeq {P Q s uLen M : ℕ} (hcop : Nat.Coprime P Q)
    (Wunspec : IndexedSeq (HomocyclicGroup (P * Q) s) uLen)
    (X : IndexedSeq (HomocyclicGroup (P * Q) s) M) (π : Equiv.Perm (Fin M)) :
    IndexedSeq (HomocyclicGroup (P * Q) s) (uLen + M) :=
  Fin.addCases Wunspec (rewiredTerm hcop X π)

/-- Protected `f`-coordinate basis selector on `HomocyclicGroup n m × ZMod n` for
`j : Fin (m + 2)`, assigning `(0, 0)` to the exempt index `0`, `(e_{r₀}, 0)` to internal
protected indices `Fin.succ (Fin.castSucc r₀)`, and `(0, 1)` to the reserve index
`Fin.succ (Fin.last m)`. -/
def exemptCapBasis (n m : ℕ) (j : Fin (m + 2)) : HomocyclicGroup n m × ZMod n :=
  Fin.cases ((0 : HomocyclicGroup n m), (0 : ZMod n))
    (fun r : Fin (m + 1) =>
      Fin.lastCases ((0 : HomocyclicGroup n m), (1 : ZMod n))
        (fun r₀ : Fin m => (Pi.single r₀ (1 : ZMod n), (0 : ZMod n))) r) j

/-- Additive extraction of protected coordinate `r : Fin (m + 1)` from `HomocyclicGroup n m × ZMod n`. -/
def exemptCapCoord {n m : ℕ} (r : Fin (m + 1)) : (HomocyclicGroup n m × ZMod n) →+ ZMod n where
  toFun w := Fin.lastCases w.2 w.1 r
  map_zero' := by
    refine Fin.lastCases ?_ (fun _ => ?_) r <;> simp
  map_add' a b := by
    refine Fin.lastCases ?_ (fun _ => ?_) r <;> simp

theorem exemptCapCoord_basis (n m : ℕ) [NeZero n] (r : Fin (m + 1)) (j : Fin (m + 2)) :
    exemptCapCoord r (exemptCapBasis n m j) = if j = Fin.succ r then 1 else 0 := by
  refine Fin.cases ?_ (fun r' => ?_) j
  · have hne : (0 : Fin (m + 2)) ≠ Fin.succ r := (Fin.succ_ne_zero r).symm
    have h0 : exemptCapBasis n m 0 = 0 := rfl
    rw [h0, map_zero]
    simp [hne]
  · simp only [exemptCapBasis, Fin.cases_succ, Fin.succ_inj]
    refine Fin.lastCases ?_ (fun r₀ => ?_) r'
    · refine Fin.lastCases ?_ (fun r₁ => ?_) r
      · simp [exemptCapCoord]
      · have hne : Fin.last m ≠ Fin.castSucc r₁ := (Fin.castSucc_ne_last r₁).symm
        simp [exemptCapCoord, hne]
    · refine Fin.lastCases ?_ (fun r₁ => ?_) r
      · have hne : Fin.castSucc r₀ ≠ Fin.last m := Fin.castSucc_ne_last r₀
        simp [exemptCapCoord, hne]
      · simp only [exemptCapCoord, Fin.lastCases_castSucc, Fin.castSucc_inj]
        by_cases hEq : r₀ = r₁
        · subst hEq; simp
        · simp [hEq]

/-- Combined `(W, cap)` ambient group `C_n^s × (C_n^m × C_n)` supporting the original coordinates
together with the `m + 1` protected cap coordinates (`m` internal and one reserve). -/
abbrev ExemptWCap (n s m : ℕ) : Type :=
  HomocyclicGroup n s × (HomocyclicGroup n m × ZMod n)

/-- Full ambient group `(C_n^s × (C_n^m × C_n)) × C_n^{m + 2}` prior to flattening into
`HomocyclicGroup n (s + 2 * m + 2) × ZMod n`. -/
abbrev ExemptAmbient (n s m : ℕ) : Type :=
  ExemptWCap n s m × HomocyclicGroup n (m + 2)

/-- Reindexing `HomocyclicGroup n a ≃+ HomocyclicGroup n b` when `a = b`. -/
def homocyclicCongr (n : ℕ) {a b : ℕ} (h : a = b) :
    HomocyclicGroup n a ≃+ HomocyclicGroup n b where
  toFun v i := v (Fin.cast h.symm i)
  invFun w j := w (Fin.cast h j)
  left_inv v := by ext j; simp
  right_inv w := by ext i; simp
  map_add' _ _ := rfl

/-- Rearrangement equivalence
`ExemptAmbient n s m ≃+ (HomocyclicGroup n s × (HomocyclicGroup n m × HomocyclicGroup n (m + 2))) × ZMod n`. -/
def exemptAmbientRearrange (n s m : ℕ) :
    ExemptAmbient n s m ≃+
      (HomocyclicGroup n s × (HomocyclicGroup n m × HomocyclicGroup n (m + 2))) × ZMod n where
  toFun p := ((p.1.1, (p.1.2.1, p.2)), p.1.2.2)
  invFun q := ((q.1.1, (q.1.2.1, q.2)), q.1.2.2)
  left_inv p := by rcases p with ⟨⟨w, ⟨f, z⟩⟩, g⟩; rfl
  right_inv q := by rcases q with ⟨⟨w, ⟨f, g⟩⟩, z⟩; rfl
  map_add' _ _ := rfl

/-- Additive equivalence flattening `ExemptAmbient n s m` onto
`HomocyclicGroup n (s + 2 * m + 2) × ZMod n` while preserving the reserve `ZMod n` factor
identically (`((0, (0, 1)), 0) ↦ (0, 1)`). -/
def exemptAmbientEquiv (n s m : ℕ) :
    ExemptAmbient n s m ≃+ HomocyclicGroup n (s + 2 * m + 2) × ZMod n :=
  let eFG : HomocyclicGroup n m × HomocyclicGroup n (m + 2) ≃+
      HomocyclicGroup n (m + (m + 2)) :=
    (homocyclicSplitEquiv n m (m + 2)).symm
  let eWFG : HomocyclicGroup n s × (HomocyclicGroup n m × HomocyclicGroup n (m + 2)) ≃+
      HomocyclicGroup n (s + 2 * m + 2) :=
    ((AddEquiv.refl (HomocyclicGroup n s)).prodCongr eFG).trans
      ((homocyclicSplitEquiv n s (m + (m + 2))).symm.trans
        (homocyclicCongr n (by omega)))
  (exemptAmbientRearrange n s m).trans (eWFG.prodCongr (AddEquiv.refl (ZMod n)))

theorem exemptAmbientEquiv_reserve (n s m : ℕ) :
    exemptAmbientEquiv n s m (((0 : HomocyclicGroup n s),
      ((0 : HomocyclicGroup n m), (1 : ZMod n))), (0 : HomocyclicGroup n (m + 2))) =
    ((0 : HomocyclicGroup n (s + 2 * m + 2)), (1 : ZMod n)) := by
  let eFG := (homocyclicSplitEquiv n m (m + 2)).symm
  let eWFG : HomocyclicGroup n s × (HomocyclicGroup n m × HomocyclicGroup n (m + 2)) ≃+
      HomocyclicGroup n (s + 2 * m + 2) :=
    ((AddEquiv.refl (HomocyclicGroup n s)).prodCongr eFG).trans
      ((homocyclicSplitEquiv n s (m + (m + 2))).symm.trans
        (homocyclicCongr n (by omega)))
  change (eWFG (0, (0, 0)), (1 : ZMod n)) = (0, 1)
  have hzero : eWFG (0 : HomocyclicGroup n s × (HomocyclicGroup n m × HomocyclicGroup n (m + 2))) =
      0 := map_zero eWFG
  exact Prod.ext hzero rfl

/-- Componentwise `ZMod n` scaling on `ExemptWCap n s m`. -/
def exemptScale {n s m : ℕ} (c : ZMod n) (v : ExemptWCap n s m) : ExemptWCap n s m :=
  (fun a => c * v.1 a, (fun b => c * v.2.1 b, c * v.2.2))

theorem exemptCapCoord_scale {n s m : ℕ} (r : Fin (m + 1)) (c : ZMod n)
    (v : ExemptWCap n s m) :
    exemptCapCoord r (exemptScale c v).2 = c * exemptCapCoord r v.2 := by
  refine Fin.lastCases ?_ (fun _ => ?_) r <;> simp [exemptCapCoord, exemptScale]

theorem nsmul_exemptScale_first {P Q s m : ℕ} (hcop : Nat.Coprime P Q)
    (v : ExemptWCap (P * Q) s m) :
    P • exemptScale (crtIdempotentNat P Q hcop : ZMod (P * Q)) v = 0 := by
  have hdvd : Q ∣ crtIdempotentNat P Q hcop :=
    Nat.dvd_of_mod_eq_zero (crtIdempotentNat_mod_right hcop)
  rcases hdvd with ⟨t, ht⟩
  have hmul : ((P : ZMod (P * Q)) * (crtIdempotentNat P Q hcop : ZMod (P * Q))) = 0 := by
    rw [← Nat.cast_mul, ht, ← mul_assoc, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext a
    simp only [Prod.smul_mk, Pi.smul_apply, Prod.fst_zero, Pi.zero_apply, exemptScale,
      nsmul_eq_mul]
    rw [← mul_assoc, hmul, zero_mul]
  · ext b
    simp only [Prod.smul_mk, Pi.smul_apply, Prod.snd_zero, Prod.fst_zero, Pi.zero_apply,
      exemptScale, nsmul_eq_mul]
    rw [← mul_assoc, hmul, zero_mul]
  · simp only [Prod.smul_mk, Prod.snd_zero, exemptScale, nsmul_eq_mul]
    rw [← mul_assoc, hmul, zero_mul]

theorem nsmul_exemptScale_second {P Q s m : ℕ} (hP : 1 < P) (hQ : 1 < Q)
    (hcop : Nat.Coprime P Q) (v : ExemptWCap (P * Q) s m) :
    Q • exemptScale (1 - (crtIdempotentNat P Q hcop : ZMod (P * Q))) v = 0 := by
  have htwo := two_le_crtIdempotentNat hP hQ hcop
  rcases dvd_crtStepNat_left hP hQ hcop with ⟨t, ht⟩
  have he : (crtIdempotentNat P Q hcop : ZMod (P * Q)) =
      (crtStepNat P Q hcop : ZMod (P * Q)) + 1 := by
    have hnat : crtIdempotentNat P Q hcop = crtStepNat P Q hcop + 1 := by
      unfold crtStepNat; omega
    rw [hnat]
    push_cast
    rfl
  have hmul : (Q : ZMod (P * Q)) * (1 - (crtIdempotentNat P Q hcop : ZMod (P * Q))) = 0 := by
    rw [he]
    have hsub : (1 : ZMod (P * Q)) - ((crtStepNat P Q hcop : ZMod (P * Q)) + 1) =
        -(crtStepNat P Q hcop : ZMod (P * Q)) := by ring
    have hqp : Q * (P * t) = (P * Q) * t := by ring
    rw [hsub, mul_neg, ← Nat.cast_mul, ht, hqp, Nat.cast_mul, ZMod.natCast_self,
      zero_mul, neg_zero]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext a
    simp only [Prod.smul_mk, Pi.smul_apply, Prod.fst_zero, Pi.zero_apply, exemptScale,
      nsmul_eq_mul]
    rw [← mul_assoc, hmul, zero_mul]
  · ext b
    simp only [Prod.smul_mk, Pi.smul_apply, Prod.snd_zero, Prod.fst_zero, Pi.zero_apply,
      exemptScale, nsmul_eq_mul]
    rw [← mul_assoc, hmul, zero_mul]
  · simp only [Prod.smul_mk, Prod.snd_zero, exemptScale, nsmul_eq_mul]
    rw [← mul_assoc, hmul, zero_mul]

/-- Structured index set for the non-reserve positions of the multiplicity-exempt CRT rewiring
sequence. -/
inductive ExemptCoreIndex (uLen m n : ℕ) : Type
  | unspec (k : Fin uLen)
  | spec (i : Fin (m + 2))
  | target
  | gateAux (i : Fin (m + 2)) (u : Fin (n - 1))
  | capMod (r : Fin (m + 1))
  | capPure (r₀ : Fin m) (u : Fin (n - 2))
  deriving DecidableEq

/-- Equivalence between `ExemptCoreIndex uLen m n` and a nested sum of standard `Fin` products. -/
def exemptCoreSumEquiv (uLen m n : ℕ) :
    ExemptCoreIndex uLen m n ≃
      ((Fin uLen ⊕ Fin (m + 2)) ⊕ (Fin 1 ⊕ (Fin (m + 2) × Fin (n - 1)))) ⊕
      (Fin (m + 1) ⊕ (Fin m × Fin (n - 2))) where
  toFun
    | .unspec k => .inl (.inl (.inl k))
    | .spec i => .inl (.inl (.inr i))
    | .target => .inl (.inr (.inl 0))
    | .gateAux i u => .inl (.inr (.inr (i, u)))
    | .capMod r => .inr (.inl r)
    | .capPure r₀ u => .inr (.inr (r₀, u))
  invFun
    | .inl (.inl (.inl k)) => .unspec k
    | .inl (.inl (.inr i)) => .spec i
    | .inl (.inr (.inl _)) => .target
    | .inl (.inr (.inr (i, u))) => .gateAux i u
    | .inr (.inl r) => .capMod r
    | .inr (.inr (r₀, u)) => .capPure r₀ u
  left_inv idx := by cases idx <;> rfl
  right_inv s := by
    rcases s with ((k | i) | (t | ⟨i, u⟩)) | (r | ⟨r₀, u⟩)
    · rfl
    · rfl
    · fin_cases t; rfl
    · rfl
    · rfl
    · rfl

instance instFintypeExemptCoreIndex (uLen m n : ℕ) : Fintype (ExemptCoreIndex uLen m n) :=
  Fintype.ofEquiv _ (exemptCoreSumEquiv uLen m n).symm

/-- Bijection between `ExemptCoreIndex uLen m n` and `Fin ((s + 2 * m + 2) * (n - 1) + 2)` when
`2 ≤ n` and `uLen + (m + 2) = s * (n - 1)`. -/
def exemptCoreFinEquiv {uLen m s n : ℕ} (hn : 2 ≤ n) (hlen : uLen + (m + 2) = s * (n - 1)) :
    ExemptCoreIndex uLen m n ≃ Fin ((s + 2 * m + 2) * (n - 1) + 2) :=
  let eLeftA : Fin uLen ⊕ Fin (m + 2) ≃ Fin (uLen + (m + 2)) := finSumFinEquiv
  let eLeftB : Fin 1 ⊕ (Fin (m + 2) × Fin (n - 1)) ≃ Fin (1 + (m + 2) * (n - 1)) :=
    (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv
  let eLeft : (Fin uLen ⊕ Fin (m + 2)) ⊕ (Fin 1 ⊕ (Fin (m + 2) × Fin (n - 1))) ≃
      Fin ((uLen + (m + 2)) + (1 + (m + 2) * (n - 1))) :=
    (Equiv.sumCongr eLeftA eLeftB).trans finSumFinEquiv
  let eRight : Fin (m + 1) ⊕ (Fin m × Fin (n - 2)) ≃ Fin ((m + 1) + m * (n - 2)) :=
    (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv
  have hcard :
      ((uLen + (m + 2)) + (1 + (m + 2) * (n - 1))) + ((m + 1) + m * (n - 2)) =
        (s + 2 * m + 2) * (n - 1) + 2 := by
    rw [hlen]
    have hmul : m * (n - 1) = m * (n - 2) + m := by
      have hn1 : n - 1 = (n - 2) + 1 := by omega
      rw [hn1, Nat.mul_add, Nat.mul_one]
    have hexpand : (s + 2 * m + 2) * (n - 1) =
        s * (n - 1) + (m + 2) * (n - 1) + m * (n - 1) := by ring
    rw [hexpand, hmul]
    omega
  (exemptCoreSumEquiv uLen m n).trans
    (((Equiv.sumCongr eLeft eRight).trans finSumFinEquiv).trans (finCongr hcard))

/-- Decomposition of a sum over `ExemptCoreIndex uLen m n` across its six constructors. -/
theorem sum_exemptCoreIndex {M : Type*} [AddCommMonoid M] {uLen m n : ℕ}
    (f : ExemptCoreIndex uLen m n → M) :
    (∑ idx : ExemptCoreIndex uLen m n, f idx) =
      (∑ k : Fin uLen, f (.unspec k)) +
      (∑ i : Fin (m + 2), f (.spec i)) +
      f .target +
      (∑ i : Fin (m + 2), ∑ u : Fin (n - 1), f (.gateAux i u)) +
      (∑ r : Fin (m + 1), f (.capMod r)) +
      (∑ r₀ : Fin m, ∑ u : Fin (n - 2), f (.capPure r₀ u)) := by
  rw [← Equiv.sum_comp (exemptCoreSumEquiv uLen m n).symm]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_one,
    exemptCoreSumEquiv, Equiv.coe_fn_symm_mk]
  abel

/-- First CRT alternative `U_i = (X_{π⁻¹ i} - X_i, f̂_{π⁻¹ i})_P` for gate `i`. -/
def exemptAltFirst {P Q s m : ℕ} (hcop : Nat.Coprime P Q)
    (X : IndexedSeq (HomocyclicGroup (P * Q) s) (m + 2))
    (π : Equiv.Perm (Fin (m + 2))) (i : Fin (m + 2)) : ExemptWCap (P * Q) s m :=
  exemptScale (crtIdempotentNat P Q hcop : ZMod (P * Q))
    (X (π.symm i) - X i, exemptCapBasis (P * Q) m (π.symm i))

/-- Second CRT alternative `V_i = (X_{π i} - X_i, f̂_i)_Q` for gate `i`. -/
def exemptAltSecond {P Q s m : ℕ} (hcop : Nat.Coprime P Q)
    (X : IndexedSeq (HomocyclicGroup (P * Q) s) (m + 2))
    (π : Equiv.Perm (Fin (m + 2))) (i : Fin (m + 2)) : ExemptWCap (P * Q) s m :=
  exemptScale (1 - (crtIdempotentNat P Q hcop : ZMod (P * Q)))
    (X (π i) - X i, exemptCapBasis (P * Q) m i)

/-- Difference `D_i = U_i - V_i` for gate `i`. -/
def exemptGateDiff {P Q s m : ℕ} (hcop : Nat.Coprime P Q)
    (X : IndexedSeq (HomocyclicGroup (P * Q) s) (m + 2))
    (π : Equiv.Perm (Fin (m + 2))) (i : Fin (m + 2)) : ExemptWCap (P * Q) s m :=
  exemptAltFirst hcop X π i - exemptAltSecond hcop X π i

theorem spec_add_exemptAltFirst_fst {P Q s m : ℕ} (hcop : Nat.Coprime P Q)
    (X : IndexedSeq (HomocyclicGroup (P * Q) s) (m + 2))
    (π : Equiv.Perm (Fin (m + 2))) (i : Fin (m + 2)) :
    X i + (exemptAltFirst hcop X π i).1 = rewiredTerm hcop X π (π.symm i) := by
  ext a
  simp only [Pi.add_apply, Pi.sub_apply, exemptAltFirst, exemptScale, rewiredTerm,
    projFirst, projSecond, Equiv.apply_symm_apply]
  ring

theorem spec_add_exemptAltSecond_fst {P Q s m : ℕ} (hcop : Nat.Coprime P Q)
    (X : IndexedSeq (HomocyclicGroup (P * Q) s) (m + 2))
    (π : Equiv.Perm (Fin (m + 2))) (i : Fin (m + 2)) :
    X i + (exemptAltSecond hcop X π i).1 = rewiredTerm hcop X π i := by
  ext a
  simp only [Pi.add_apply, Pi.sub_apply, exemptAltSecond, exemptScale, rewiredTerm,
    projFirst, projSecond]
  ring

/-- Core non-reserve sequence for multiplicity-exempt CRT rewiring over `ExemptCoreIndex`. -/
def exemptCoreSeq {P Q s uLen m : ℕ} (hcop : Nat.Coprime P Q)
    (Wunspec : IndexedSeq (HomocyclicGroup (P * Q) s) uLen)
    (X : IndexedSeq (HomocyclicGroup (P * Q) s) (m + 2))
    (π : Equiv.Perm (Fin (m + 2)))
    (tStar : HomocyclicGroup (P * Q) s) :
    ExemptCoreIndex uLen m (P * Q) → ExemptAmbient (P * Q) s m
  | .unspec k => (((Wunspec k, (0, 0))), 0)
  | .spec i =>
      (((X i, (0, 0)) + crtStepNat P Q hcop • exemptGateDiff hcop X π i),
        Pi.single i (1 : ZMod (P * Q)))
  | .target =>
      (((-tStar, (0, 0)) + ∑ i : Fin (m + 2), crtStepNat P Q hcop • exemptGateDiff hcop X π i),
        fun _ => (1 : ZMod (P * Q)))
  | .gateAux i u =>
      ((if u.val < crtStepNat P Q hcop then -exemptGateDiff hcop X π i else 0),
        Pi.single i (1 : ZMod (P * Q)))
  | .capMod r =>
      (((-rewiredTerm hcop X π (Fin.succ r), exemptCapBasis (P * Q) m (Fin.succ r))), 0)
  | .capPure r₀ _ =>
      (((0, exemptCapBasis (P * Q) m (Fin.succ (Fin.castSucc r₀)))), 0)

/-- Full sequence (including the `P * Q - 2` pure reserve copies) over
`ExemptCoreIndex uLen m (P * Q) ⊕ Fin (P * Q - 2)`. -/
def exemptFullSeq {P Q s uLen m : ℕ} (hcop : Nat.Coprime P Q)
    (Wunspec : IndexedSeq (HomocyclicGroup (P * Q) s) uLen)
    (X : IndexedSeq (HomocyclicGroup (P * Q) s) (m + 2))
    (π : Equiv.Perm (Fin (m + 2)))
    (tStar : HomocyclicGroup (P * Q) s) :
    ExemptCoreIndex uLen m (P * Q) ⊕ Fin (P * Q - 2) → ExemptAmbient (P * Q) s m :=
  Sum.elim (exemptCoreSeq hcop Wunspec X π tStar)
    (fun _ => (((0 : HomocyclicGroup (P * Q) s),
      ((0 : HomocyclicGroup (P * Q) m), (1 : ZMod (P * Q)))),
      (0 : HomocyclicGroup (P * Q) (m + 2))))

/-- Zero-sumfreeness of `exemptFullSeq` under the multiplicity-exempt omitted-target hypothesis
`tStar ∉ Σ₀(W') ∪ (Σ₀(W') + A_0)`. -/
theorem exemptFullSeq_zeroSumFree {P Q s uLen m : ℕ}
    (hP : 1 < P) (hQ : 1 < Q) (hcop : Nat.Coprime P Q)
    (Wunspec : IndexedSeq (HomocyclicGroup (P * Q) s) uLen)
    (X : IndexedSeq (HomocyclicGroup (P * Q) s) (m + 2))
    (hW : IsZeroSumFree (Fin.addCases Wunspec X))
    (π : Equiv.Perm (Fin (m + 2)))
    (tStar : HomocyclicGroup (P * Q) s)
    (hOmit : ∀ J : Finset (Fin (uLen + (m + 2))),
      subseqSum (rewiredSeq hcop Wunspec X π) J ≠ tStar ∧
      subseqSum (rewiredSeq hcop Wunspec X π) J + rewiredTerm hcop X π 0 ≠ tStar)
    (I : Finset (ExemptCoreIndex uLen m (P * Q) ⊕ Fin (P * Q - 2)))
    (hI : I.Nonempty)
    (hsum : (∑ idx ∈ I, exemptFullSeq hcop Wunspec X π tStar idx) = 0) : False := by
  classical
  let n : ℕ := P * Q
  let K : ℕ := crtStepNat P Q hcop
  have hn : 6 ≤ n := six_le_mul_of_coprime hP hQ hcop
  have : NeZero n := ⟨by omega⟩
  have hK_lt : K < n - 1 := crtStepNat_lt_pred hP hQ hcop
  let Junspec : Finset (Fin uLen) :=
    Finset.univ.filter (fun k => Sum.inl (.unspec k) ∈ I)
  let Jspec : Finset (Fin (m + 2)) :=
    Finset.univ.filter (fun i => Sum.inl (.spec i) ∈ I)
  let z : ℕ := if Sum.inl .target ∈ I then 1 else 0
  have hz_le : z ≤ 1 := by dsimp [z]; split_ifs <;> omega
  let xBit : Fin (m + 2) → ℕ := fun i => if i ∈ Jspec then 1 else 0
  have hx_le : ∀ i, xBit i ≤ 1 := fun i => by dsimp [xBit]; split_ifs <;> omega
  let Jgate : Fin (m + 2) → Finset (Fin (n - 1)) :=
    fun i => Finset.univ.filter (fun u => Sum.inl (.gateAux i u) ∈ I)
  let Jmod : Finset (Fin (m + 1)) :=
    Finset.univ.filter (fun r => Sum.inl (.capMod r) ∈ I)
  let cMod : Fin (m + 1) → ℕ := fun r => if r ∈ Jmod then 1 else 0
  have hcMod_le : ∀ r, cMod r ≤ 1 := fun r => by dsimp [cMod]; split_ifs <;> omega
  let JpureInt : Fin m → Finset (Fin (n - 2)) :=
    fun r₀ => Finset.univ.filter (fun u => Sum.inl (.capPure r₀ u) ∈ I)
  let Jres : Finset (Fin (n - 2)) :=
    Finset.univ.filter (fun u => Sum.inr u ∈ I)
  let pureCnt : Fin (m + 1) → ℕ :=
    Fin.lastCases Jres.card (fun r₀ => (JpureInt r₀).card)
  have hpure_le : ∀ r, pureCnt r ≤ n - 2 := by
    intro r
    refine Fin.lastCases ?_ (fun r₀ => ?_) r
    · simpa [pureCnt] using Finset.card_le_univ Jres
    · simpa [pureCnt] using Finset.card_le_univ (JpureInt r₀)
  -- Rewrite the subset sum over `I` as an unconstrained sum over `univ` with `if · ∈ I`.
  have hsum_univ :
      (∑ idx : ExemptCoreIndex uLen m n ⊕ Fin (n - 2),
        if idx ∈ I then exemptFullSeq hcop Wunspec X π tStar idx else 0) = 0 := by
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun idx => idx ∈ I) = I := by
      ext idx; simp
    rw [hfilt]
    exact hsum
  rw [Fintype.sum_sum_type, sum_exemptCoreIndex] at hsum_univ
  -- Extract the gate-coordinate equation `.2 i = 0` for each `i : Fin (m + 2)`.
  have hgate_eq : ∀ i : Fin (m + 2),
      (z : ZMod n) + (xBit i : ZMod n) + ((Jgate i).card : ZMod n) = 0 := by
    intro i
    let gateProj : ExemptAmbient n s m →+ ZMod n :=
      { toFun := fun p => p.2 i, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have h2 := congrArg gateProj hsum_univ
    simp only [map_add, map_sum, map_zero] at h2
    change
      (∑ k : Fin uLen,
        (if (Sum.inl (.unspec k) : ExemptCoreIndex uLen m n ⊕ Fin (n - 2)) ∈ I then
          exemptFullSeq hcop Wunspec X π tStar (Sum.inl (.unspec k)) else 0).2 i) +
      (∑ j : Fin (m + 2),
        (if (Sum.inl (.spec j) : ExemptCoreIndex uLen m n ⊕ Fin (n - 2)) ∈ I then
          exemptFullSeq hcop Wunspec X π tStar (Sum.inl (.spec j)) else 0).2 i) +
      (if (Sum.inl .target : ExemptCoreIndex uLen m n ⊕ Fin (n - 2)) ∈ I then
        exemptFullSeq hcop Wunspec X π tStar (Sum.inl .target) else 0).2 i +
      (∑ j : Fin (m + 2), ∑ u : Fin (n - 1),
        (if (Sum.inl (.gateAux j u) : ExemptCoreIndex uLen m n ⊕ Fin (n - 2)) ∈ I then
          exemptFullSeq hcop Wunspec X π tStar (Sum.inl (.gateAux j u)) else 0).2 i) +
      (∑ r : Fin (m + 1),
        (if (Sum.inl (.capMod r) : ExemptCoreIndex uLen m n ⊕ Fin (n - 2)) ∈ I then
          exemptFullSeq hcop Wunspec X π tStar (Sum.inl (.capMod r)) else 0).2 i) +
      (∑ r₀ : Fin m, ∑ u : Fin (n - 2),
        (if (Sum.inl (.capPure r₀ u) : ExemptCoreIndex uLen m n ⊕ Fin (n - 2)) ∈ I then
          exemptFullSeq hcop Wunspec X π tStar (Sum.inl (.capPure r₀ u)) else 0).2 i) +
      (∑ u : Fin (n - 2),
        (if (Sum.inr u : ExemptCoreIndex uLen m n ⊕ Fin (n - 2)) ∈ I then
          exemptFullSeq hcop Wunspec X π tStar (Sum.inr u) else 0).2 i) = 0 at h2
    have hunspec0 : (∑ k : Fin uLen,
        (if (Sum.inl (.unspec k) : ExemptCoreIndex uLen m n ⊕ Fin (n - 2)) ∈ I then
          exemptFullSeq hcop Wunspec X π tStar (Sum.inl (.unspec k)) else 0).2 i) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      split_ifs <;> rfl
    have hmod0 : (∑ r : Fin (m + 1),
        (if (Sum.inl (.capMod r) : ExemptCoreIndex uLen m n ⊕ Fin (n - 2)) ∈ I then
          exemptFullSeq hcop Wunspec X π tStar (Sum.inl (.capMod r)) else 0).2 i) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      split_ifs <;> rfl
    have hpure0 : (∑ r₀ : Fin m, ∑ u : Fin (n - 2),
        (if (Sum.inl (.capPure r₀ u) : ExemptCoreIndex uLen m n ⊕ Fin (n - 2)) ∈ I then
          exemptFullSeq hcop Wunspec X π tStar (Sum.inl (.capPure r₀ u)) else 0).2 i) = 0 := by
      refine Finset.sum_eq_zero fun r₀ _ => Finset.sum_eq_zero fun u _ => ?_
      split_ifs <;> rfl
    have hres0 : (∑ u : Fin (n - 2),
        (if (Sum.inr u : ExemptCoreIndex uLen m n ⊕ Fin (n - 2)) ∈ I then
          exemptFullSeq hcop Wunspec X π tStar (Sum.inr u) else 0).2 i) = 0 := by
      refine Finset.sum_eq_zero fun u _ => ?_
      split_ifs <;> rfl
    have hspec_i : (∑ j : Fin (m + 2),
        (if (Sum.inl (.spec j) : ExemptCoreIndex uLen m n ⊕ Fin (n - 2)) ∈ I then
          exemptFullSeq hcop Wunspec X π tStar (Sum.inl (.spec j)) else 0).2 i) =
        (xBit i : ZMod n) := by
      rw [Finset.sum_eq_single i]
      · dsimp [xBit, Jspec, exemptFullSeq, exemptCoreSeq]
        by_cases hmem : Sum.inl (ExemptCoreIndex.spec i) ∈ I <;> simp [hmem]
      · intro j _ hne
        split_ifs <;> simp [exemptFullSeq, exemptCoreSeq, Pi.single_eq_of_ne (Ne.symm hne)]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    have htarg_i :
        (if (Sum.inl .target : ExemptCoreIndex uLen m n ⊕ Fin (n - 2)) ∈ I then
          exemptFullSeq hcop Wunspec X π tStar (Sum.inl .target) else 0).2 i =
        (z : ZMod n) := by
      dsimp [z, exemptFullSeq, exemptCoreSeq]
      split_ifs <;> simp
    have haux_i : (∑ j : Fin (m + 2), ∑ u : Fin (n - 1),
        (if (Sum.inl (.gateAux j u) : ExemptCoreIndex uLen m n ⊕ Fin (n - 2)) ∈ I then
          exemptFullSeq hcop Wunspec X π tStar (Sum.inl (.gateAux j u)) else 0).2 i) =
        ((Jgate i).card : ZMod n) := by
      rw [Finset.sum_eq_single i]
      · have hinner : ∀ u : Fin (n - 1),
            (if (Sum.inl (.gateAux i u) : ExemptCoreIndex uLen m n ⊕ Fin (n - 2)) ∈ I then
              exemptFullSeq hcop Wunspec X π tStar (Sum.inl (.gateAux i u)) else 0).2 i =
            if u ∈ Jgate i then (1 : ZMod n) else 0 := by
          intro u
          dsimp [Jgate, exemptFullSeq, exemptCoreSeq]
          by_cases hmem : Sum.inl (ExemptCoreIndex.gateAux i u) ∈ I <;> simp [hmem]
        simp_rw [hinner]
        rw [← Finset.sum_filter]
        have hf : Finset.univ.filter (fun u => u ∈ Jgate i) = Jgate i := by ext u; simp
        rw [hf, Finset.sum_const, nsmul_eq_mul, mul_one]
      · intro j _ hne
        refine Finset.sum_eq_zero fun u _ => ?_
        split_ifs <;> simp [exemptFullSeq, exemptCoreSeq, Pi.single_eq_of_ne (Ne.symm hne)]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    rw [hunspec0, hspec_i, htarg_i, haux_i, hmod0, hpure0, hres0] at h2
    linear_combination h2
  -- Extract the `ExemptWCap` equation `.1 = 0`.
  let gateNet : Fin (m + 2) → ExemptWCap n s m := fun i =>
    (z + xBit i) • (K • exemptGateDiff hcop X π i) -
      ((Jgate i).filter (fun u => u.val < K)).card • exemptGateDiff hcop X π i
  have hwcap_eq :
      (∑ k ∈ Junspec, ((Wunspec k, ((0 : HomocyclicGroup n m), (0 : ZMod n))) : ExemptWCap n s m)) +
      (∑ i ∈ Jspec, ((X i, ((0 : HomocyclicGroup n m), (0 : ZMod n))) : ExemptWCap n s m)) +
      z • ((-tStar, ((0 : HomocyclicGroup n m), (0 : ZMod n))) : ExemptWCap n s m) +
      (∑ i : Fin (m + 2), gateNet i) +
      (∑ r ∈ Jmod, ((-rewiredTerm hcop X π (Fin.succ r),
        exemptCapBasis n m (Fin.succ r)) : ExemptWCap n s m)) +
      (∑ r₀ : Fin m, (JpureInt r₀).card •
        (((0 : HomocyclicGroup n s),
          exemptCapBasis n m (Fin.succ (Fin.castSucc r₀))) : ExemptWCap n s m)) +
      Jres.card • (((0 : HomocyclicGroup n s),
        ((0 : HomocyclicGroup n m), (1 : ZMod n))) : ExemptWCap n s m) = 0 := by
    let wcapProj : ExemptAmbient n s m →+ ExemptWCap n s m :=
      { toFun := Prod.fst, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have h1 := congrArg wcapProj hsum_univ
    simp only [map_add, map_sum, map_zero] at h1
    change
      (∑ k : Fin uLen,
        (if (Sum.inl (.unspec k) : ExemptCoreIndex uLen m n ⊕ Fin (n - 2)) ∈ I then
          exemptFullSeq hcop Wunspec X π tStar (Sum.inl (.unspec k)) else 0).1) +
      (∑ i : Fin (m + 2),
        (if (Sum.inl (.spec i) : ExemptCoreIndex uLen m n ⊕ Fin (n - 2)) ∈ I then
          exemptFullSeq hcop Wunspec X π tStar (Sum.inl (.spec i)) else 0).1) +
      (if (Sum.inl .target : ExemptCoreIndex uLen m n ⊕ Fin (n - 2)) ∈ I then
        exemptFullSeq hcop Wunspec X π tStar (Sum.inl .target) else 0).1 +
      (∑ i : Fin (m + 2), ∑ u : Fin (n - 1),
        (if (Sum.inl (.gateAux i u) : ExemptCoreIndex uLen m n ⊕ Fin (n - 2)) ∈ I then
          exemptFullSeq hcop Wunspec X π tStar (Sum.inl (.gateAux i u)) else 0).1) +
      (∑ r : Fin (m + 1),
        (if (Sum.inl (.capMod r) : ExemptCoreIndex uLen m n ⊕ Fin (n - 2)) ∈ I then
          exemptFullSeq hcop Wunspec X π tStar (Sum.inl (.capMod r)) else 0).1) +
      (∑ r₀ : Fin m, ∑ u : Fin (n - 2),
        (if (Sum.inl (.capPure r₀ u) : ExemptCoreIndex uLen m n ⊕ Fin (n - 2)) ∈ I then
          exemptFullSeq hcop Wunspec X π tStar (Sum.inl (.capPure r₀ u)) else 0).1) +
      (∑ u : Fin (n - 2),
        (if (Sum.inr u : ExemptCoreIndex uLen m n ⊕ Fin (n - 2)) ∈ I then
          exemptFullSeq hcop Wunspec X π tStar (Sum.inr u) else 0).1) = 0 at h1
    have hunspec1 :
        (∑ k : Fin uLen,
          (if (Sum.inl (.unspec k) : ExemptCoreIndex uLen m n ⊕ Fin (n - 2)) ∈ I then
            exemptFullSeq hcop Wunspec X π tStar (Sum.inl (.unspec k)) else 0).1) =
        ∑ k ∈ Junspec, (Wunspec k, ((0 : HomocyclicGroup n m), (0 : ZMod n))) := by
      have hinner : ∀ k : Fin uLen,
          (if (Sum.inl (.unspec k) : ExemptCoreIndex uLen m n ⊕ Fin (n - 2)) ∈ I then
            exemptFullSeq hcop Wunspec X π tStar (Sum.inl (.unspec k)) else 0).1 =
          if k ∈ Junspec then
            (Wunspec k, ((0 : HomocyclicGroup n m), (0 : ZMod n))) else 0 := by
        intro k
        dsimp [Junspec, exemptFullSeq, exemptCoreSeq]
        by_cases hmem : Sum.inl (ExemptCoreIndex.unspec k) ∈ I <;> simp [hmem]
      simp_rw [hinner, ← Finset.sum_filter]
      have hf : Finset.univ.filter (fun k => k ∈ Junspec) = Junspec := by ext k; simp
      rw [hf]
    have hspec1 :
        (∑ i : Fin (m + 2),
          (if (Sum.inl (.spec i) : ExemptCoreIndex uLen m n ⊕ Fin (n - 2)) ∈ I then
            exemptFullSeq hcop Wunspec X π tStar (Sum.inl (.spec i)) else 0).1) =
        (∑ i ∈ Jspec, (X i, ((0 : HomocyclicGroup n m), (0 : ZMod n)))) +
        (∑ i : Fin (m + 2), xBit i • (K • exemptGateDiff hcop X π i)) := by
      have hterm : ∀ i : Fin (m + 2),
          (if (Sum.inl (.spec i) : ExemptCoreIndex uLen m n ⊕ Fin (n - 2)) ∈ I then
            exemptFullSeq hcop Wunspec X π tStar (Sum.inl (.spec i)) else 0).1 =
          (if i ∈ Jspec then (X i, ((0 : HomocyclicGroup n m), (0 : ZMod n))) else 0) +
          xBit i • (K • exemptGateDiff hcop X π i) := by
        intro i
        dsimp [xBit, Jspec, exemptFullSeq, exemptCoreSeq, K]
        by_cases hmem : Sum.inl (ExemptCoreIndex.spec i) ∈ I <;> simp [hmem]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_filter]
      have hf : Finset.univ.filter (fun i => i ∈ Jspec) = Jspec := by ext i; simp
      rw [hf]
    have htarg1 :
        (if (Sum.inl .target : ExemptCoreIndex uLen m n ⊕ Fin (n - 2)) ∈ I then
          exemptFullSeq hcop Wunspec X π tStar (Sum.inl .target) else 0).1 =
        z • ((-tStar, ((0 : HomocyclicGroup n m), (0 : ZMod n))) : ExemptWCap n s m) +
        ∑ i : Fin (m + 2), z • (K • exemptGateDiff hcop X π i) := by
      dsimp [z, exemptFullSeq, exemptCoreSeq, K]
      by_cases hmem : (Sum.inl ExemptCoreIndex.target :
          ExemptCoreIndex uLen m n ⊕ Fin (n - 2)) ∈ I
      · simp [hmem]
      · simp [hmem]; rfl
    have haux1 :
        (∑ i : Fin (m + 2), ∑ u : Fin (n - 1),
          (if (Sum.inl (.gateAux i u) : ExemptCoreIndex uLen m n ⊕ Fin (n - 2)) ∈ I then
            exemptFullSeq hcop Wunspec X π tStar (Sum.inl (.gateAux i u)) else 0).1) =
        ∑ i : Fin (m + 2),
          -(((Jgate i).filter (fun u => u.val < K)).card • exemptGateDiff hcop X π i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hinner : ∀ u : Fin (n - 1),
          (if (Sum.inl (.gateAux i u) : ExemptCoreIndex uLen m n ⊕ Fin (n - 2)) ∈ I then
            exemptFullSeq hcop Wunspec X π tStar (Sum.inl (.gateAux i u)) else 0).1 =
          if u ∈ (Jgate i).filter (fun u => u.val < K) then
            -exemptGateDiff hcop X π i else 0 := by
        intro u
        dsimp [Jgate, exemptFullSeq, exemptCoreSeq, K]
        by_cases hmem : Sum.inl (ExemptCoreIndex.gateAux i u) ∈ I
        · by_cases hlt : u.val < crtStepNat P Q hcop <;> simp [hmem, hlt]
        · simp [hmem]
      simp_rw [hinner, ← Finset.sum_filter]
      have hf : Finset.univ.filter (fun u => u ∈ (Jgate i).filter (fun u => u.val < K)) =
          (Jgate i).filter (fun u => u.val < K) := by ext u; simp
      rw [hf, Finset.sum_const, smul_neg]
    have hmod1 :
        (∑ r : Fin (m + 1),
          (if (Sum.inl (.capMod r) : ExemptCoreIndex uLen m n ⊕ Fin (n - 2)) ∈ I then
            exemptFullSeq hcop Wunspec X π tStar (Sum.inl (.capMod r)) else 0).1) =
        ∑ r ∈ Jmod, (-rewiredTerm hcop X π (Fin.succ r), exemptCapBasis n m (Fin.succ r)) := by
      have hinner : ∀ r : Fin (m + 1),
          (if (Sum.inl (.capMod r) : ExemptCoreIndex uLen m n ⊕ Fin (n - 2)) ∈ I then
            exemptFullSeq hcop Wunspec X π tStar (Sum.inl (.capMod r)) else 0).1 =
          if r ∈ Jmod then
            (-rewiredTerm hcop X π (Fin.succ r), exemptCapBasis n m (Fin.succ r)) else 0 := by
        intro r
        dsimp [Jmod, exemptFullSeq, exemptCoreSeq, n]
        by_cases hmem : Sum.inl (ExemptCoreIndex.capMod r) ∈ I <;> simp [hmem]
      simp_rw [hinner, ← Finset.sum_filter]
      have hf : Finset.univ.filter (fun r => r ∈ Jmod) = Jmod := by ext r; simp
      rw [hf]
    have hpure1 :
        (∑ r₀ : Fin m, ∑ u : Fin (n - 2),
          (if (Sum.inl (.capPure r₀ u) : ExemptCoreIndex uLen m n ⊕ Fin (n - 2)) ∈ I then
            exemptFullSeq hcop Wunspec X π tStar (Sum.inl (.capPure r₀ u)) else 0).1) =
        ∑ r₀ : Fin m, (JpureInt r₀).card •
          (((0 : HomocyclicGroup n s),
            exemptCapBasis n m (Fin.succ (Fin.castSucc r₀))) : ExemptWCap n s m) := by
      refine Finset.sum_congr rfl fun r₀ _ => ?_
      have hinner : ∀ u : Fin (n - 2),
          (if (Sum.inl (.capPure r₀ u) : ExemptCoreIndex uLen m n ⊕ Fin (n - 2)) ∈ I then
            exemptFullSeq hcop Wunspec X π tStar (Sum.inl (.capPure r₀ u)) else 0).1 =
          if u ∈ JpureInt r₀ then
            ((0 : HomocyclicGroup n s), exemptCapBasis n m (Fin.succ (Fin.castSucc r₀))) else 0 := by
        intro u
        dsimp [JpureInt, exemptFullSeq, exemptCoreSeq, n]
        by_cases hmem : Sum.inl (ExemptCoreIndex.capPure r₀ u) ∈ I <;> simp [hmem]
      simp_rw [hinner, ← Finset.sum_filter]
      have hf : Finset.univ.filter (fun u => u ∈ JpureInt r₀) = JpureInt r₀ := by ext u; simp
      rw [hf, Finset.sum_const]
    have hres1 :
        (∑ u : Fin (n - 2),
          (if (Sum.inr u : ExemptCoreIndex uLen m n ⊕ Fin (n - 2)) ∈ I then
            exemptFullSeq hcop Wunspec X π tStar (Sum.inr u) else 0).1) =
        Jres.card • (((0 : HomocyclicGroup n s),
          ((0 : HomocyclicGroup n m), (1 : ZMod n))) : ExemptWCap n s m) := by
      have hinner : ∀ u : Fin (n - 2),
          (if (Sum.inr u : ExemptCoreIndex uLen m n ⊕ Fin (n - 2)) ∈ I then
            exemptFullSeq hcop Wunspec X π tStar (Sum.inr u) else 0).1 =
          if u ∈ Jres then
            ((0 : HomocyclicGroup n s), ((0 : HomocyclicGroup n m), (1 : ZMod n))) else 0 := by
        intro u
        dsimp [Jres, exemptFullSeq, exemptCoreSeq]
        by_cases hmem : (Sum.inr u : ExemptCoreIndex uLen m n ⊕ Fin (n - 2)) ∈ I <;> simp [hmem]
      simp_rw [hinner, ← Finset.sum_filter]
      have hf : Finset.univ.filter (fun u => u ∈ Jres) = Jres := by ext u; simp
      rw [hf, Finset.sum_const]
    rw [hunspec1, hspec1, htarg1, haux1, hmod1, hpure1, hres1] at h1
    have hgate_sum :
        (∑ i : Fin (m + 2), z • (K • exemptGateDiff hcop X π i)) +
        (∑ i : Fin (m + 2), xBit i • (K • exemptGateDiff hcop X π i)) +
        (∑ i : Fin (m + 2),
          -(((Jgate i).filter (fun u => u.val < K)).card • exemptGateDiff hcop X π i)) =
        ∑ i : Fin (m + 2), gateNet i := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [gateNet]
      rw [add_nsmul, sub_eq_add_neg]
    rw [← h1]
    rw [← hgate_sum]
    abel
  -- Helper evaluating `exemptCapCoord r` on the pure + reserve cap sum.
  have hpure_coord : ∀ r : Fin (m + 1),
      exemptCapCoord r
        ((∑ r₀ : Fin m, (JpureInt r₀).card •
          (((0 : HomocyclicGroup n s),
            exemptCapBasis n m (Fin.succ (Fin.castSucc r₀))) : ExemptWCap n s m)) +
        Jres.card • (((0 : HomocyclicGroup n s),
          ((0 : HomocyclicGroup n m), (1 : ZMod n))) : ExemptWCap n s m)).2 =
      (pureCnt r : ZMod n) := by
    intro r
    rw [Prod.snd_add, map_add]
    have hsum_snd :
        (∑ r₀ : Fin m, (JpureInt r₀).card •
          (((0 : HomocyclicGroup n s),
            exemptCapBasis n m (Fin.succ (Fin.castSucc r₀))) : ExemptWCap n s m)).2 =
        ∑ r₀ : Fin m, (JpureInt r₀).card •
          exemptCapBasis n m (Fin.succ (Fin.castSucc r₀)) := by
      classical
      have : ∀ (S : Finset (Fin m)) (g : Fin m → ExemptWCap n s m),
          (∑ x ∈ S, g x).2 = ∑ x ∈ S, (g x).2 := fun S g =>
        Finset.induction_on S rfl (fun a S' ha ih => by simp [Finset.sum_insert ha, ih])
      rw [this]
      rfl
    have hres_snd :
        (Jres.card • (((0 : HomocyclicGroup n s),
          ((0 : HomocyclicGroup n m), (1 : ZMod n))) : ExemptWCap n s m)).2 =
        Jres.card • ((0 : HomocyclicGroup n m), (1 : ZMod n)) := by
      simp [Prod.smul_mk]
    rw [hsum_snd, hres_snd, map_sum]
    refine Fin.lastCases ?_ (fun r₁ => ?_) r
    · have h0 : (∑ x : Fin m,
          exemptCapCoord (Fin.last m)
            ((JpureInt x).card • exemptCapBasis n m (Fin.succ (Fin.castSucc x)))) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [map_nsmul, exemptCapCoord_basis]
        simp
      rw [h0, zero_add, map_nsmul]
      simp [pureCnt, exemptCapCoord]
    · have hres_zero : exemptCapCoord (Fin.castSucc r₁)
          (Jres.card • ((0 : HomocyclicGroup n m), (1 : ZMod n))) = 0 := by
        rw [map_nsmul]
        simp [exemptCapCoord]
      rw [hres_zero, add_zero, Finset.sum_eq_single r₁]
      · rw [map_nsmul, exemptCapCoord_basis]
        simp [pureCnt]
      · intro x _ hne
        rw [map_nsmul, exemptCapCoord_basis]
        simp [hne]
      · intro hr₁; exact False.elim (hr₁ (Finset.mem_univ r₁))
  have hmod_coord : ∀ r : Fin (m + 1),
      exemptCapCoord r
        (∑ r' ∈ Jmod, ((-rewiredTerm hcop X π (Fin.succ r'),
          exemptCapBasis n m (Fin.succ r')) : ExemptWCap n s m)).2 =
      (cMod r : ZMod n) := by
    intro r
    have hsum_snd :
        (∑ r' ∈ Jmod, ((-rewiredTerm hcop X π (Fin.succ r'),
          exemptCapBasis n m (Fin.succ r')) : ExemptWCap n s m)).2 =
        ∑ r' ∈ Jmod, exemptCapBasis n m (Fin.succ r') := by
      refine Finset.induction_on Jmod rfl fun a S' ha ih => ?_
      simp [Finset.sum_insert ha, ih]
    rw [hsum_snd, map_sum]
    by_cases hr : r ∈ Jmod
    · rw [Finset.sum_eq_single r]
      · simp [exemptCapCoord_basis, cMod, hr]
      · intro r' _ hne
        have hne' : Fin.succ r' ≠ Fin.succ r := fun h => hne (Fin.succ_inj.mp h)
        simp [exemptCapCoord_basis, hne']
      · intro hnot; exact False.elim (hnot hr)
    · have h0 : (∑ r' ∈ Jmod, exemptCapCoord r (exemptCapBasis n m (Fin.succ r'))) = 0 := by
        refine Finset.sum_eq_zero fun r' hr' => ?_
        have hne : r' ≠ r := fun h => hr (h ▸ hr')
        have hne' : Fin.succ r' ≠ Fin.succ r := fun h => hne (Fin.succ_inj.mp h)
        simp [exemptCapCoord_basis, hne']
      rw [h0]
      simp [cMod, hr]
  -- Split on `z = 0` vs `z = 1`.
  interval_cases hz : z
  · -- Case `z = 0`.
    have hgate0 : ∀ i : Fin (m + 2),
        (xBit i = 0 → Jgate i = ∅) ∧ gateNet i = 0 := by
      intro i
      have hgi := hgate_eq i
      rw [Nat.cast_zero, zero_add] at hgi
      have hbal := gate_balance_at_zero hn hK_lt (exemptGateDiff hcop X π i)
        (hx_le i) (Jgate i) hgi
      rcases hbal with ⟨hx0, hJ0⟩ | ⟨⟨hx1, _⟩, hnet0⟩
      · refine ⟨fun _ => hJ0, ?_⟩
        dsimp [gateNet]
        rw [hz, hx0, hJ0]
        simp
      · refine ⟨fun hx0 => by omega, ?_⟩
        dsimp [gateNet]
        rw [hz, zero_add]
        exact hnet0
    have hgate_sum0 : (∑ i : Fin (m + 2), gateNet i) = 0 :=
      Finset.sum_eq_zero fun i _ => (hgate0 i).2
    -- Every protected cap coordinate gives `cMod r + pureCnt r = 0`.
    have hcap0 : ∀ r : Fin (m + 1), cMod r = 0 ∧ pureCnt r = 0 := by
      intro r
      have hcoord := congrArg (fun w : ExemptWCap n s m => exemptCapCoord r w.2) hwcap_eq
      rw [hgate_sum0] at hcoord
      simp only [zero_smul, add_zero, Prod.snd_add, Prod.snd_zero, map_add, map_zero] at hcoord
      have hunspec_c : exemptCapCoord r
          (∑ k ∈ Junspec, ((Wunspec k, ((0 : HomocyclicGroup n m), (0 : ZMod n))) :
            ExemptWCap n s m)).2 = 0 := by
        have : (∑ k ∈ Junspec, ((Wunspec k, ((0 : HomocyclicGroup n m), (0 : ZMod n))) :
            ExemptWCap n s m)).2 = 0 :=
          Finset.induction_on Junspec rfl fun a S' ha ih => by simp [Finset.sum_insert ha, ih]
        rw [this, map_zero]
      have hspec_c : exemptCapCoord r
          (∑ i ∈ Jspec, ((X i, ((0 : HomocyclicGroup n m), (0 : ZMod n))) :
            ExemptWCap n s m)).2 = 0 := by
        have : (∑ i ∈ Jspec, ((X i, ((0 : HomocyclicGroup n m), (0 : ZMod n))) :
            ExemptWCap n s m)).2 = 0 :=
          Finset.induction_on Jspec rfl fun a S' ha ih => by simp [Finset.sum_insert ha, ih]
        rw [this, map_zero]
      have hpure_r := hpure_coord r
      rw [Prod.snd_add, map_add] at hpure_r
      rw [hunspec_c, hspec_c, hmod_coord r, zero_add, zero_add] at hcoord
      have hcomb : ((cMod r + pureCnt r : ℕ) : ZMod n) = 0 := by
        push_cast
        rw [← hpure_r]
        linear_combination hcoord
      have hdiv : n ∣ (cMod r + pureCnt r) :=
        (ZMod.natCast_eq_zero_iff (cMod r + pureCnt r) n).mp hcomb
      have hle_tot : cMod r + pureCnt r ≤ n - 1 := by
        have := hcMod_le r
        have := hpure_le r
        omega
      have hzero : cMod r + pureCnt r = 0 := by
        by_contra hpos
        have hge : n ≤ cMod r + pureCnt r := Nat.le_of_dvd (by omega) hdiv
        omega
      omega
    have hJmod_empty : Jmod = ∅ := by
      ext r
      simp only [Finset.notMem_empty, iff_false]
      intro hr
      have hc1 : cMod r = 1 := by simp [cMod, hr]
      have hc0 := (hcap0 r).1
      omega
    -- Now the `.1` sum in `HomocyclicGroup n s` gives a zero sum in `W`.
    have hW_zero : (∑ k ∈ Junspec, Wunspec k) + (∑ i ∈ Jspec, X i) = 0 := by
      have hfst := congrArg Prod.fst hwcap_eq
      rw [hgate_sum0, hJmod_empty] at hfst
      simp only [zero_smul, add_zero, Finset.sum_empty, Prod.fst_add, Prod.fst_zero] at hfst
      have hfst_u : (∑ k ∈ Junspec, ((Wunspec k, ((0 : HomocyclicGroup n m), (0 : ZMod n))) :
          ExemptWCap n s m)).1 = ∑ k ∈ Junspec, Wunspec k :=
        Finset.induction_on Junspec rfl fun a S' ha ih => by simp [Finset.sum_insert ha, ih]
      have hfst_s : (∑ i ∈ Jspec, ((X i, ((0 : HomocyclicGroup n m), (0 : ZMod n))) :
          ExemptWCap n s m)).1 = ∑ i ∈ Jspec, X i :=
        Finset.induction_on Jspec rfl fun a S' ha ih => by simp [Finset.sum_insert ha, ih]
      have hfst_p : (∑ r₀ : Fin m, (JpureInt r₀).card •
          (((0 : HomocyclicGroup n s),
            exemptCapBasis n m (Fin.succ (Fin.castSucc r₀))) : ExemptWCap n s m)).1 = 0 := by
        have : ∀ (S : Finset (Fin m)) (g : Fin m → ExemptWCap n s m),
            (∑ x ∈ S, g x).1 = ∑ x ∈ S, (g x).1 := fun S g =>
          Finset.induction_on S rfl fun a S' ha ih => by simp [Finset.sum_insert ha, ih]
        rw [this]
        refine Finset.sum_eq_zero fun r₀ _ => ?_
        simp [Prod.smul_mk]
      have hfst_r : (Jres.card • (((0 : HomocyclicGroup n s),
          ((0 : HomocyclicGroup n m), (1 : ZMod n))) : ExemptWCap n s m)).1 = 0 := by
        simp [Prod.smul_mk]
      rw [hfst_u, hfst_s, hfst_p, hfst_r, add_zero, add_zero] at hfst
      exact hfst
    have hJunspec_empty : Junspec = ∅ := by
      by_contra hne
      rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨k₀, hk₀⟩
      let JW : Finset (Fin (uLen + (m + 2))) :=
        Junspec.map ⟨Fin.castAdd (m + 2), Fin.castAdd_injective _ _⟩ ∪
        Jspec.map ⟨Fin.natAdd uLen, Fin.natAdd_injective _ _⟩
      have hdisj : Disjoint
          (Junspec.map ⟨Fin.castAdd (m + 2), Fin.castAdd_injective _ _⟩)
          (Jspec.map ⟨Fin.natAdd uLen, Fin.natAdd_injective _ _⟩) := by
        rw [Finset.disjoint_left]
        intro idx hL hR
        rcases Finset.mem_map.mp hL with ⟨k, _, rfl⟩
        rcases Finset.mem_map.mp hR with ⟨i, _, hEq⟩
        have hval := congrArg Fin.val hEq
        simp at hval
        omega
      have hJW_sum : subseqSum (Fin.addCases Wunspec X) JW = 0 := by
        simp [JW, subseqSum, Finset.sum_union hdisj, hW_zero]
      exact hW JW ⟨Fin.castAdd (m + 2) k₀, Finset.mem_union_left _
        (Finset.mem_map.mpr ⟨k₀, hk₀, rfl⟩)⟩ hJW_sum
    have hJspec_empty : Jspec = ∅ := by
      by_contra hne
      rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨i₀, hi₀⟩
      let JW : Finset (Fin (uLen + (m + 2))) :=
        Jspec.map ⟨Fin.natAdd uLen, Fin.natAdd_injective _ _⟩
      have hJW_sum : subseqSum (Fin.addCases Wunspec X) JW = 0 := by
        rw [hJunspec_empty, Finset.sum_empty, zero_add] at hW_zero
        simp [JW, subseqSum, hW_zero]
      exact hW JW ⟨Fin.natAdd uLen i₀, Finset.mem_map.mpr ⟨i₀, hi₀, rfl⟩⟩ hJW_sum
    -- Show every index in `I` is impossible, contradicting `hI`.
    rcases hI with ⟨idx, hidx⟩
    rcases idx with (coreIdx | uRes)
    · cases coreIdx with
      | unspec k =>
          have hk : k ∈ Junspec := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hidx⟩
          rw [hJunspec_empty] at hk; exact Finset.notMem_empty k hk
      | spec i =>
          have hi : i ∈ Jspec := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hidx⟩
          rw [hJspec_empty] at hi; exact Finset.notMem_empty i hi
      | target =>
          have hz1 : z = 1 := by dsimp [z]; simp [hidx]
          omega
      | gateAux i u =>
          have hx0 : xBit i = 0 := by simp [xBit, hJspec_empty]
          have hJg0 := (hgate0 i).1 hx0
          have hu : u ∈ Jgate i := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hidx⟩
          rw [hJg0] at hu; exact Finset.notMem_empty u hu
      | capMod r =>
          have hr : r ∈ Jmod := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hidx⟩
          rw [hJmod_empty] at hr; exact Finset.notMem_empty r hr
      | capPure r₀ u =>
          have hp0 : (JpureInt r₀).card = 0 := by
            simpa [pureCnt] using (hcap0 (Fin.castSucc r₀)).2
          have hu : u ∈ JpureInt r₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hidx⟩
          rw [Finset.card_eq_zero.mp hp0] at hu; exact Finset.notMem_empty u hu
    · have hr0 : Jres.card = 0 := by
        simpa [pureCnt] using (hcap0 (Fin.last m)).2
      have hu : uRes ∈ Jres := Finset.mem_filter.mpr ⟨Finset.mem_univ uRes, hidx⟩
      rw [Finset.card_eq_zero.mp hr0] at hu; exact Finset.notMem_empty uRes hu
  · -- Case `z = 1`.
    let eZ : ZMod n := (crtIdempotentNat P Q hcop : ZMod n)
    have hgate1 : ∀ i : Fin (m + 2),
        (i ∉ Jspec → gateNet i = 0) ∧
        (i ∈ Jspec → gateNet i = exemptAltFirst hcop X π i ∨
          gateNet i = exemptAltSecond hcop X π i) := by
      intro i
      have hgi := hgate_eq i
      rw [Nat.cast_one] at hgi
      have hU : P • exemptAltFirst hcop X π i = 0 := nsmul_exemptScale_first hcop _
      have hV : Q • exemptAltSecond hcop X π i = 0 := nsmul_exemptScale_second hP hQ hcop _
      have hbal := gate_balance_at_one hP hQ hcop hU hV (hx_le i) (Jgate i) hgi
      rcases hbal with ⟨hx0, hnet0⟩ | ⟨hx1, hnetUV⟩
      · have hnot : i ∉ Jspec := by
          intro hmem
          have : xBit i = 1 := by dsimp [xBit]; simp [hmem]
          omega
        refine ⟨fun _ => ?_, fun hmem => False.elim (hnot hmem)⟩
        dsimp [gateNet]
        rw [hz]
        exact hnet0
      · have hmem : i ∈ Jspec := by
          by_contra hnot
          have : xBit i = 0 := by dsimp [xBit]; simp [hnot]
          omega
        refine ⟨fun hnot => False.elim (hnot hmem), fun _ => ?_⟩
        dsimp [gateNet]
        rw [hz]
        exact hnetUV
    let JP : Finset (Fin (m + 2)) :=
      Jspec.filter (fun i => gateNet i = exemptAltFirst hcop X π i)
    let JQ : Finset (Fin (m + 2)) :=
      Jspec.filter (fun i => gateNet i ≠ exemptAltFirst hcop X π i)
    let SP : Finset (Fin (m + 2)) := Finset.univ.filter (fun j => π j ∈ JP)
    let bP : Fin (m + 2) → ℕ := fun j => if j ∈ SP then 1 else 0
    let bQ : Fin (m + 2) → ℕ := fun j => if j ∈ JQ then 1 else 0
    have hbP_le : ∀ j, bP j ≤ 1 := fun j => by dsimp [bP]; split_ifs <;> omega
    have hbQ_le : ∀ j, bQ j ≤ 1 := fun j => by dsimp [bQ]; split_ifs <;> omega
    -- Combine `(X i, 0) + gateNet i` over all `i : Fin (m + 2)`.
    have hspec_gate_comb :
        (∑ i ∈ Jspec, ((X i, ((0 : HomocyclicGroup n m), (0 : ZMod n))) : ExemptWCap n s m)) +
        (∑ i : Fin (m + 2), gateNet i) =
        (∑ j ∈ SP, (rewiredTerm hcop X π j,
          (exemptScale eZ ((0 : HomocyclicGroup n s), exemptCapBasis n m j)).2)) +
        (∑ j ∈ JQ, (rewiredTerm hcop X π j,
          (exemptScale (1 - eZ) ((0 : HomocyclicGroup n s), exemptCapBasis n m j)).2)) := by
      have hgate_restrict : (∑ i : Fin (m + 2), gateNet i) = ∑ i ∈ Jspec, gateNet i := by
        rw [← Finset.sum_subset (Finset.subset_univ Jspec)]
        intro i _ hnot
        exact (hgate1 i).1 hnot
      rw [hgate_restrict, ← Finset.sum_add_distrib]
      have hsplit_PQ :
          (∑ i ∈ Jspec, (((X i, ((0 : HomocyclicGroup n m), (0 : ZMod n))) : ExemptWCap n s m) +
            gateNet i)) =
          (∑ i ∈ JP, (((X i, ((0 : HomocyclicGroup n m), (0 : ZMod n))) : ExemptWCap n s m) +
            gateNet i)) +
          (∑ i ∈ JQ, (((X i, ((0 : HomocyclicGroup n m), (0 : ZMod n))) : ExemptWCap n s m) +
            gateNet i)) := by
        dsimp [JP, JQ]
        exact (Finset.sum_filter_add_sum_filter_not Jspec
          (fun i => gateNet i = exemptAltFirst hcop X π i) _).symm
      rw [hsplit_PQ]
      congr 1
      · have hJP_rw :
            (∑ i ∈ JP, (((X i, ((0 : HomocyclicGroup n m), (0 : ZMod n))) : ExemptWCap n s m) +
              gateNet i)) =
            ∑ i ∈ JP, (rewiredTerm hcop X π (π.symm i),
              (exemptScale eZ ((0 : HomocyclicGroup n s), exemptCapBasis n m (π.symm i))).2) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hEq : gateNet i = exemptAltFirst hcop X π i := (Finset.mem_filter.mp hi).2
          rw [hEq]
          refine Prod.ext (spec_add_exemptAltFirst_fst hcop X π i) ?_
          simp [exemptAltFirst, exemptScale, eZ, n]
        rw [hJP_rw]
        have hJP_f : JP = Finset.univ.filter (fun i => i ∈ JP) := by ext i; simp
        have hSP_f : SP = Finset.univ.filter (fun j => j ∈ SP) := by ext j; simp
        nth_rw 1 [hJP_f]
        nth_rw 1 [hSP_f]
        rw [Finset.sum_filter, Finset.sum_filter]
        rw [← Equiv.sum_comp π]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hmem : π j ∈ JP
        · have hjSP : j ∈ SP := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hmem⟩
          simp [hmem, hjSP]
        · have hjSP : j ∉ SP := fun h => hmem (Finset.mem_filter.mp h).2
          simp [hmem, hjSP]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hi_spec : i ∈ Jspec := (Finset.mem_filter.mp hi).1
        have hi_ne : gateNet i ≠ exemptAltFirst hcop X π i := (Finset.mem_filter.mp hi).2
        have hEq : gateNet i = exemptAltSecond hcop X π i := by
          rcases (hgate1 i).2 hi_spec with h1 | h2
          · exact False.elim (hi_ne h1)
          · exact h2
        rw [hEq]
        refine Prod.ext (spec_add_exemptAltSecond_fst hcop X π i) ?_
        simp [exemptAltSecond, exemptScale, eZ, n]
    -- Check every protected cap coordinate `r : Fin (m + 1)`.
    have hcap_bounds : ∀ r : Fin (m + 1),
        cMod r ≤ bP (Fin.succ r) + bQ (Fin.succ r) ∧
        bP (Fin.succ r) + bQ (Fin.succ r) - cMod r ≤ 1 := by
      intro r
      have hcoord := congrArg (fun w : ExemptWCap n s m => exemptCapCoord r w.2) hwcap_eq
      have hrearr :
          (∑ k ∈ Junspec, ((Wunspec k, ((0 : HomocyclicGroup n m), (0 : ZMod n))) :
            ExemptWCap n s m)) +
          (∑ i ∈ Jspec, ((X i, ((0 : HomocyclicGroup n m), (0 : ZMod n))) : ExemptWCap n s m)) +
          (1 : ℕ) • ((-tStar, ((0 : HomocyclicGroup n m), (0 : ZMod n))) : ExemptWCap n s m) +
          (∑ i : Fin (m + 2), gateNet i) =
          (∑ k ∈ Junspec, ((Wunspec k, ((0 : HomocyclicGroup n m), (0 : ZMod n))) :
            ExemptWCap n s m)) +
          (1 : ℕ) • ((-tStar, ((0 : HomocyclicGroup n m), (0 : ZMod n))) : ExemptWCap n s m) +
          ((∑ i ∈ Jspec, ((X i, ((0 : HomocyclicGroup n m), (0 : ZMod n))) : ExemptWCap n s m)) +
            (∑ i : Fin (m + 2), gateNet i)) := by abel
      rw [hrearr, hspec_gate_comb] at hcoord
      simp only [Prod.snd_add, Prod.snd_zero, map_add, map_zero] at hcoord
      have hunspec_c : exemptCapCoord r
          (∑ k ∈ Junspec, ((Wunspec k, ((0 : HomocyclicGroup n m), (0 : ZMod n))) :
            ExemptWCap n s m)).2 = 0 := by
        have : (∑ k ∈ Junspec, ((Wunspec k, ((0 : HomocyclicGroup n m), (0 : ZMod n))) :
            ExemptWCap n s m)).2 = 0 :=
          Finset.induction_on Junspec rfl fun a S' ha ih => by simp [Finset.sum_insert ha, ih]
        rw [this, map_zero]
      have htarg_c : exemptCapCoord r
          ((1 : ℕ) • ((-tStar, ((0 : HomocyclicGroup n m), (0 : ZMod n))) :
            ExemptWCap n s m)).2 = 0 := by
        rw [one_smul]
        exact map_zero (exemptCapCoord r)
      have hSP_c : exemptCapCoord r
          (∑ j ∈ SP, (rewiredTerm hcop X π j,
            (exemptScale eZ ((0 : HomocyclicGroup n s), exemptCapBasis n m j)).2)).2 =
          (bP (Fin.succ r) : ZMod n) * eZ := by
        have hsnd : (∑ j ∈ SP, (rewiredTerm hcop X π j,
            (exemptScale eZ ((0 : HomocyclicGroup n s), exemptCapBasis n m j)).2)).2 =
            ∑ j ∈ SP, (exemptScale eZ ((0 : HomocyclicGroup n s), exemptCapBasis n m j)).2 :=
          Finset.induction_on SP rfl fun a S' ha ih => by simp [Finset.sum_insert ha, ih]
        rw [hsnd, map_sum]
        by_cases hmem : Fin.succ r ∈ SP
        · rw [Finset.sum_eq_single (Fin.succ r)]
          · rw [exemptCapCoord_scale, exemptCapCoord_basis]
            simp [bP, hmem, mul_comm]
          · intro j _ hne
            rw [exemptCapCoord_scale, exemptCapCoord_basis]
            simp [hne]
          · intro hnot; exact False.elim (hnot hmem)
        · have h0 : (∑ j ∈ SP,
              exemptCapCoord r (exemptScale eZ ((0 : HomocyclicGroup n s), exemptCapBasis n m j)).2) = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            have hne : j ≠ Fin.succ r := fun h => hmem (h ▸ hj)
            rw [exemptCapCoord_scale, exemptCapCoord_basis]
            simp [hne]
          rw [h0]
          simp [bP, hmem]
      have hJQ_c : exemptCapCoord r
          (∑ j ∈ JQ, (rewiredTerm hcop X π j,
            (exemptScale (1 - eZ) ((0 : HomocyclicGroup n s), exemptCapBasis n m j)).2)).2 =
          (bQ (Fin.succ r) : ZMod n) * (1 - eZ) := by
        have hsnd : (∑ j ∈ JQ, (rewiredTerm hcop X π j,
            (exemptScale (1 - eZ) ((0 : HomocyclicGroup n s), exemptCapBasis n m j)).2)).2 =
            ∑ j ∈ JQ, (exemptScale (1 - eZ) ((0 : HomocyclicGroup n s), exemptCapBasis n m j)).2 :=
          Finset.induction_on JQ rfl fun a S' ha ih => by simp [Finset.sum_insert ha, ih]
        rw [hsnd, map_sum]
        by_cases hmem : Fin.succ r ∈ JQ
        · rw [Finset.sum_eq_single (Fin.succ r)]
          · rw [exemptCapCoord_scale, exemptCapCoord_basis]
            simp [bQ, hmem, mul_comm]
          · intro j _ hne
            rw [exemptCapCoord_scale, exemptCapCoord_basis]
            simp [hne]
          · intro hnot; exact False.elim (hnot hmem)
        · have h0 : (∑ j ∈ JQ,
              exemptCapCoord r (exemptScale (1 - eZ) ((0 : HomocyclicGroup n s), exemptCapBasis n m j)).2) = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            have hne : j ≠ Fin.succ r := fun h => hmem (h ▸ hj)
            rw [exemptCapCoord_scale, exemptCapCoord_basis]
            simp [hne]
          rw [h0]
          simp [bQ, hmem]
      have hpure_r := hpure_coord r
      rw [Prod.snd_add, map_add] at hpure_r
      rw [hunspec_c, htarg_c, hSP_c, hJQ_c, hmod_coord r] at hcoord
      have hmod_eq :
          (bP (Fin.succ r) : ZMod n) * eZ + (bQ (Fin.succ r) : ZMod n) * (1 - eZ) +
          ((cMod r + pureCnt r : ℕ) : ZMod n) = 0 := by
        push_cast
        rw [← hpure_r]
        linear_combination hcoord
      exact cap_coord_multiplicity_bound hn eZ
        (hbP_le (Fin.succ r)) (hbQ_le (Fin.succ r)) (hcMod_le r) (hpure_le r) hmod_eq
    -- Extract the `.1` (`HomocyclicGroup n s`) equation and contradict `hOmit`.
    let mult : Fin (m + 2) → ℕ :=
      Fin.cases (bP 0 + bQ 0) (fun r => bP (Fin.succ r) + bQ (Fin.succ r) - cMod r)
    have hfst := congrArg Prod.fst hwcap_eq
    have hrearr :
        (∑ k ∈ Junspec, ((Wunspec k, ((0 : HomocyclicGroup n m), (0 : ZMod n))) :
          ExemptWCap n s m)) +
        (∑ i ∈ Jspec, ((X i, ((0 : HomocyclicGroup n m), (0 : ZMod n))) : ExemptWCap n s m)) +
        (1 : ℕ) • ((-tStar, ((0 : HomocyclicGroup n m), (0 : ZMod n))) : ExemptWCap n s m) +
        (∑ i : Fin (m + 2), gateNet i) =
        (∑ k ∈ Junspec, ((Wunspec k, ((0 : HomocyclicGroup n m), (0 : ZMod n))) :
          ExemptWCap n s m)) +
        (1 : ℕ) • ((-tStar, ((0 : HomocyclicGroup n m), (0 : ZMod n))) : ExemptWCap n s m) +
        ((∑ i ∈ Jspec, ((X i, ((0 : HomocyclicGroup n m), (0 : ZMod n))) : ExemptWCap n s m)) +
          (∑ i : Fin (m + 2), gateNet i)) := by abel
    rw [hrearr, hspec_gate_comb, one_smul] at hfst
    simp only [Prod.fst_add, Prod.fst_zero] at hfst
    have hfst_u : (∑ k ∈ Junspec, ((Wunspec k, ((0 : HomocyclicGroup n m), (0 : ZMod n))) :
        ExemptWCap n s m)).1 = ∑ k ∈ Junspec, Wunspec k :=
      Finset.induction_on Junspec rfl fun a S' ha ih => by simp [Finset.sum_insert ha, ih]
    have hfst_SP : (∑ j ∈ SP, (rewiredTerm hcop X π j,
        (exemptScale eZ ((0 : HomocyclicGroup n s), exemptCapBasis n m j)).2)).1 =
        ∑ j : Fin (m + 2), bP j • rewiredTerm hcop X π j := by
      have h1 : (∑ j ∈ SP, (rewiredTerm hcop X π j,
          (exemptScale eZ ((0 : HomocyclicGroup n s), exemptCapBasis n m j)).2)).1 =
          ∑ j ∈ SP, rewiredTerm hcop X π j :=
        Finset.induction_on SP rfl fun a S' ha ih => by simp [Finset.sum_insert ha, ih]
      have hf : SP = Finset.univ.filter (fun j => j ∈ SP) := by ext j; simp
      rw [h1]
      nth_rw 1 [hf]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [bP]
      by_cases hmem : j ∈ SP <;> simp [hmem]
    have hfst_JQ : (∑ j ∈ JQ, (rewiredTerm hcop X π j,
        (exemptScale (1 - eZ) ((0 : HomocyclicGroup n s), exemptCapBasis n m j)).2)).1 =
        ∑ j : Fin (m + 2), bQ j • rewiredTerm hcop X π j := by
      have h1 : (∑ j ∈ JQ, (rewiredTerm hcop X π j,
          (exemptScale (1 - eZ) ((0 : HomocyclicGroup n s), exemptCapBasis n m j)).2)).1 =
          ∑ j ∈ JQ, rewiredTerm hcop X π j :=
        Finset.induction_on JQ rfl fun a S' ha ih => by simp [Finset.sum_insert ha, ih]
      have hf : JQ = Finset.univ.filter (fun j => j ∈ JQ) := by ext j; simp
      rw [h1]
      nth_rw 1 [hf]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [bQ]
      by_cases hmem : j ∈ JQ <;> simp [hmem]
    have hfst_mod : (∑ r ∈ Jmod, ((-rewiredTerm hcop X π (Fin.succ r),
        exemptCapBasis n m (Fin.succ r)) : ExemptWCap n s m)).1 =
        ∑ r : Fin (m + 1), -(cMod r • rewiredTerm hcop X π (Fin.succ r)) := by
      have h1 : (∑ r ∈ Jmod, ((-rewiredTerm hcop X π (Fin.succ r),
          exemptCapBasis n m (Fin.succ r)) : ExemptWCap n s m)).1 =
          ∑ r ∈ Jmod, -rewiredTerm hcop X π (Fin.succ r) :=
        Finset.induction_on Jmod rfl fun a S' ha ih => by simp [Finset.sum_insert ha, ih]
      have hf : Jmod = Finset.univ.filter (fun r => r ∈ Jmod) := by ext r; simp
      rw [h1]
      nth_rw 1 [hf]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp [cMod]
      by_cases hmem : r ∈ Jmod <;> simp [hmem]
    have hfst_p : (∑ r₀ : Fin m, (JpureInt r₀).card •
        (((0 : HomocyclicGroup n s),
          exemptCapBasis n m (Fin.succ (Fin.castSucc r₀))) : ExemptWCap n s m)).1 = 0 := by
      have : ∀ (S : Finset (Fin m)) (g : Fin m → ExemptWCap n s m),
          (∑ x ∈ S, g x).1 = ∑ x ∈ S, (g x).1 := fun S g =>
        Finset.induction_on S rfl fun a S' ha ih => by simp [Finset.sum_insert ha, ih]
      rw [this]
      refine Finset.sum_eq_zero fun r₀ _ => ?_
      simp [Prod.smul_mk]
    have hfst_r : (Jres.card • (((0 : HomocyclicGroup n s),
        ((0 : HomocyclicGroup n m), (1 : ZMod n))) : ExemptWCap n s m)).1 = 0 := by
      simp [Prod.smul_mk]
    rw [hfst_u, hfst_SP, hfst_JQ, hfst_mod, hfst_p, hfst_r, add_zero, add_zero] at hfst
    have hmult_sum :
        (∑ j : Fin (m + 2), bP j • rewiredTerm hcop X π j) +
        (∑ j : Fin (m + 2), bQ j • rewiredTerm hcop X π j) +
        (∑ r : Fin (m + 1), -(cMod r • rewiredTerm hcop X π (Fin.succ r))) =
        ∑ j : Fin (m + 2), mult j • rewiredTerm hcop X π j := by
      rw [← Finset.sum_add_distrib, Fin.sum_univ_succ (fun j =>
        bP j • rewiredTerm hcop X π j + bQ j • rewiredTerm hcop X π j),
        Fin.sum_univ_succ (fun j => mult j • rewiredTerm hcop X π j)]
      rw [add_assoc, ← Finset.sum_add_distrib]
      congr 1
      · simp [mult, add_nsmul]
      · refine Finset.sum_congr rfl fun r _ => ?_
        dsimp [mult]
        rw [← add_nsmul]
        have hsplit_m : bP (Fin.succ r) + bQ (Fin.succ r) =
            (bP (Fin.succ r) + bQ (Fin.succ r) - cMod r) + cMod r :=
          (Nat.sub_add_cancel (hcap_bounds r).1).symm
        nth_rw 1 [hsplit_m]
        rw [add_nsmul, add_neg_cancel_right]
    have htot_eq :
        (∑ k ∈ Junspec, Wunspec k) +
        (∑ j : Fin (m + 2), mult j • rewiredTerm hcop X π j) = tStar := by
      have h2 :
          (∑ k ∈ Junspec, Wunspec k) + -tStar +
          ((∑ j : Fin (m + 2), bP j • rewiredTerm hcop X π j) +
           (∑ j : Fin (m + 2), bQ j • rewiredTerm hcop X π j) +
           (∑ r : Fin (m + 1), -(cMod r • rewiredTerm hcop X π (Fin.succ r)))) = 0 := by
        rw [← hfst]; abel
      rw [hmult_sum] at h2
      exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; rw [← h2]; abel)
    let JA : Finset (Fin (m + 2)) := Finset.univ.filter (fun j => 1 ≤ mult j)
    let Jrew : Finset (Fin (uLen + (m + 2))) :=
      Junspec.map ⟨Fin.castAdd (m + 2), Fin.castAdd_injective _ _⟩ ∪
      JA.map ⟨Fin.natAdd uLen, Fin.natAdd_injective _ _⟩
    have hdisj_rew : Disjoint
        (Junspec.map ⟨Fin.castAdd (m + 2), Fin.castAdd_injective _ _⟩)
        (JA.map ⟨Fin.natAdd uLen, Fin.natAdd_injective _ _⟩) := by
      rw [Finset.disjoint_left]
      intro idx hL hR
      rcases Finset.mem_map.mp hL with ⟨k, _, rfl⟩
      rcases Finset.mem_map.mp hR with ⟨j, _, hEq⟩
      have hval := congrArg Fin.val hEq
      simp at hval
      omega
    have hJrew_eval :
        subseqSum (rewiredSeq hcop Wunspec X π) Jrew =
        (∑ k ∈ Junspec, Wunspec k) + (∑ j ∈ JA, rewiredTerm hcop X π j) := by
      simp [Jrew, subseqSum, rewiredSeq, Finset.sum_union hdisj_rew]
    have hmult_succ_le : ∀ r : Fin (m + 1), mult (Fin.succ r) ≤ 1 := fun r => (hcap_bounds r).2
    have hmult0_le : mult 0 ≤ 2 := by
      change bP 0 + bQ 0 ≤ 2
      have := hbP_le 0
      have := hbQ_le 0
      omega
    by_cases hm0 : mult 0 ≤ 1
    · have hA_eq :
          (∑ j : Fin (m + 2), mult j • rewiredTerm hcop X π j) =
          ∑ j ∈ JA, rewiredTerm hcop X π j := by
        dsimp [JA]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj_le : mult j ≤ 1 := Fin.cases hm0 hmult_succ_le j
        interval_cases mult j <;> simp
      rw [hA_eq, ← hJrew_eval] at htot_eq
      exact (hOmit Jrew).1 htot_eq
    · have hm0_eq : mult 0 = 2 := by omega
      have hA_eq :
          (∑ j : Fin (m + 2), mult j • rewiredTerm hcop X π j) =
          (∑ j ∈ JA, rewiredTerm hcop X π j) + rewiredTerm hcop X π 0 := by
        dsimp [JA]
        rw [Finset.sum_filter,
          Fin.sum_univ_succ (fun j => mult j • rewiredTerm hcop X π j),
          Fin.sum_univ_succ (fun j => if 1 ≤ mult j then rewiredTerm hcop X π j else 0)]
        have hite_two : (if (1 : ℕ) ≤ 2 then rewiredTerm hcop X π 0 else 0) =
            rewiredTerm hcop X π 0 := by simp
        rw [hm0_eq, hite_two]
        have htail :
            (∑ r : Fin (m + 1), mult (Fin.succ r) • rewiredTerm hcop X π (Fin.succ r)) =
            ∑ r : Fin (m + 1),
              if 1 ≤ mult (Fin.succ r) then rewiredTerm hcop X π (Fin.succ r) else 0 := by
          refine Finset.sum_congr rfl fun r _ => ?_
          have hr_le := hmult_succ_le r
          interval_cases mult (Fin.succ r) <;> simp
        rw [htail, two_nsmul]
        abel
      rw [hA_eq, ← add_assoc, ← hJrew_eval] at htot_eq
      exact (hOmit Jrew).2 htot_eq

/-- **Sharpened Multiplicity-Exempt CRT Rewiring (`Sharpened Lemma 3.2`)**:
Given coprime `P, Q > 1`, a zero-sumfree sequence `W = Wunspec ++ X` of length `s * (P * Q - 1)`
over `HomocyclicGroup (P * Q) s` with `m + 2 ≥ 2` specified terms `X`, a permutation `π` of
`Fin (m + 2)`, and a target `tStar` omitted by both `Σ₀(W')` and `Σ₀(W') + A_0` (where index `0` is
multiplicity-exempt), there exists a basis-reserve gadget of step rank `s + 2 * m + 2` (full rank
`R = s + 2 * (m + 2) - 1`, strictly one rank smaller than `s + 2 * (m + 2)`). -/
theorem exists_basisReserveGadget_multiplicityExemptRewiring
    {P Q s uLen m : ℕ} (hP : 1 < P) (hQ : 1 < Q) (hcop : Nat.Coprime P Q)
    (Wunspec : IndexedSeq (HomocyclicGroup (P * Q) s) uLen)
    (X : IndexedSeq (HomocyclicGroup (P * Q) s) (m + 2))
    (hlen : uLen + (m + 2) = s * (P * Q - 1))
    (hW : IsZeroSumFree (Fin.addCases Wunspec X))
    (π : Equiv.Perm (Fin (m + 2)))
    (tStar : HomocyclicGroup (P * Q) s)
    (hOmit : ∀ J : Finset (Fin (uLen + (m + 2))),
      subseqSum (rewiredSeq hcop Wunspec X π) J ≠ tStar ∧
      subseqSum (rewiredSeq hcop Wunspec X π) J + rewiredTerm hcop X π 0 ≠ tStar) :
    ∃ Pseq : IndexedSeq (HomocyclicGroup (P * Q) (s + 2 * m + 2) × ZMod (P * Q))
      ((s + 2 * m + 2) * (P * Q - 1) + 2),
      IsBasisReserveGadget Pseq := by
  have hn : 6 ≤ P * Q := six_le_mul_of_coprime hP hQ hcop
  let eIdx := exemptCoreFinEquiv (by omega : 2 ≤ P * Q) hlen
  let eAmb := exemptAmbientEquiv (P * Q) s m
  let Pseq : IndexedSeq (HomocyclicGroup (P * Q) (s + 2 * m + 2) × ZMod (P * Q))
      ((s + 2 * m + 2) * (P * Q - 1) + 2) :=
    fun idx => eAmb (exemptCoreSeq hcop Wunspec X π tStar (eIdx.symm idx))
  refine ⟨Pseq, ?_⟩
  intro I hI hsum
  let toSumEquiv : Fin (((s + 2 * m + 2) * (P * Q - 1) + 2) + (P * Q - 2)) ≃
      ExemptCoreIndex uLen m (P * Q) ⊕ Fin (P * Q - 2) :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr eIdx.symm (Equiv.refl (Fin (P * Q - 2))))
  let Imap := I.map toSumEquiv.toEmbedding
  have hImap_sum : (∑ idx ∈ Imap, exemptFullSeq hcop Wunspec X π tStar idx) = 0 := by
    apply eAmb.injective
    rw [map_zero, map_sum, Finset.sum_map]
    have hpoint : ∀ x : Fin (((s + 2 * m + 2) * (P * Q - 1) + 2) + (P * Q - 2)),
        eAmb (exemptFullSeq hcop Wunspec X π tStar (toSumEquiv.toEmbedding x)) =
        Fin.addCases Pseq
          (fun _ : Fin (P * Q - 2) =>
            ((0 : HomocyclicGroup (P * Q) (s + 2 * m + 2)), (1 : ZMod (P * Q)))) x := by
      intro x
      refine Fin.addCases (fun i => ?_) (fun j => ?_) x
      · simp only [Fin.addCases_left, Equiv.coe_toEmbedding]
        have hleft : toSumEquiv (Fin.castAdd (P * Q - 2) i) = Sum.inl (eIdx.symm i) := by
          simp [toSumEquiv]
        rw [hleft]
        rfl
      · simp only [Fin.addCases_right, Equiv.coe_toEmbedding]
        have hright : toSumEquiv (Fin.natAdd ((s + 2 * m + 2) * (P * Q - 1) + 2) j) =
            Sum.inr j := by
          simp [toSumEquiv]
        rw [hright]
        exact exemptAmbientEquiv_reserve (P * Q) s m
    simp_rw [hpoint]
    exact hsum
  exact exemptFullSeq_zeroSumFree hP hQ hcop Wunspec X hW π tStar hOmit Imap hI.map hImap_sum

end MultiplicityExemptRewiring

end TruthMines.Results.DavenportConstantHomocyclicBounds
