module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.DividedPowers.Padic
public import Mathlib.Tactic.LinearCombination
public import TruthMines.Core.NumberTheory.PadicHodge.DividedPowerCompletion

/-!
# The universal property of the completed divided power envelope

Let `A → B` and `ξ ∈ A` satisfy `IsDivPowBase` (see `DividedPowerCompletion.lean`). Assume that `B`
is a domain, complete for `(ξ)`, that `p` is prime, and that `A` is `p`-adically complete. Let `R`
be the ring `divPowCompletion p B ξ` of the sums `∑ a_n ξ^n / n!` in `B` with `a_n → 0` for the
`p`-adic topology of `A`, which is `p`-adically complete. This file proves that `R` is the
`p`-adically complete divided power envelope of the ideal `(ξ)` of `A`:

* `divPowIdealDividedPowers`: the ideal `R ∩ ξ B` of `R` has divided powers `x ↦ x ^ n / n!`.
* `existsUnique_ringHom_of_dividedPowers`: a homomorphism `f` from `A` to a `p`-adically complete
  ring `S`, such that `f ξ` is in an ideal with divided powers `γ`, extends uniquely to a
  homomorphism `R → S` with `ξ^n / n! ↦ γ_n (f ξ)`. (This does not use that `A` is complete.)

So the completed envelope, which is defined without `B`, embeds in `B`. For `A_cris` and `B_dR⁺`
this is a theorem of Fontaine.

The main step is `HasDivPowSum.exists_isAdicNull_of_zero`, which describes the sequences `a` with
`∑ a_n ξ^n / n! = 0` in `B`. They are the sequences `a_n = n y_{n-1} - ξ y_n`, where `y` tends to
`0`. To find `y`, one divides by `ξ` successively, since the partial sums of the series are
divisible by high powers of `ξ`. To prove that `y` tends to `0`, assume that `p ^ m` divides `y_n`
for all large `n`. If `p` divides `n`, then `p ^ (m + 1)` divides `n y_{n-1}` and `a_n`, hence
`ξ y_n`, hence `y_n`, because `ξ` is not a zero divisor modulo `p`. By the same relation
`p ^ (m + 1)` divides all the following terms.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque 223 (1994), 59–101, 2.2, 2.3 and
  4.1.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.PadicHodge

open Finset Filter Ideal

variable (p : ℕ) {A : Type*} (B : Type*) [CommRing A] [CommRing B] [Algebra A B] [Algebra ℚ B]
  (ξ : A)

section Kernel

variable {p B ξ} [IsDivPowBase p B ξ] [IsDomain B]

omit [Algebra ℚ B] [IsDomain B] in
theorem algebraMap_xi_ne_zero (p : ℕ) [IsDivPowBase p B ξ] : algebraMap A B ξ ≠ 0 :=
  (map_ne_zero_iff _ (IsDivPowBase.injective p ξ)).2 (IsDivPowBase.ne_zero p B)

/-- If `c ξ^n / n!` is in `(ξ) ^ (n + 1)`, then `c` is a multiple of `ξ`. -/
theorem dvd_of_mul_divPow_mem (p : ℕ) [IsDivPowBase p B ξ] {c : A} {n : ℕ}
    (h : algebraMap A B c * divPow (algebraMap A B ξ) n ∈ span {algebraMap A B ξ} ^ (n + 1)) :
    ξ ∣ c := by
  refine IsDivPowBase.dvd_of_mem_span p (B := B) c (mem_span_singleton.2 ?_)
  have h1 := Ideal.mul_mem_left _ (n.factorial : B) h
  rw [mul_left_comm, factorial_mul_divPow, mem_span_singleton_pow, pow_succ,
    mul_comm _ (_ ^ n)] at h1
  exact (mul_dvd_mul_iff_left (pow_ne_zero n (algebraMap_xi_ne_zero p))).1 h1

theorem divPow_ne_zero (p : ℕ) [IsDivPowBase p B ξ] (n : ℕ) : divPow (algebraMap A B ξ) n ≠ 0 :=
  fun h ↦ pow_ne_zero n (algebraMap_xi_ne_zero (B := B) (ξ := ξ) p) (by
    rw [← factorial_mul_divPow, h, mul_zero])

/-- **The relations between the coefficients.** Let `∑ a_n ξ^n / n! = 0` in `B`, with `a_n`
tending to `0`. Then the formal series `∑ a_n X^[n]` of divided powers is `(X - ξ) ∑ y_n X^[n]`,
where `y_n` tends to `0`. -/
theorem HasDivPowSum.exists_isAdicNull_of_zero [NeZero p] {a : ℕ → A}
    (ha : IsAdicNull (span {(p : A)}) a) (h : HasDivPowSum ξ a (0 : B)) :
    ∃ y : ℕ → A, IsAdicNull (span {(p : A)}) y ∧ a 0 = -(ξ * y 0) ∧
      ∀ n, a (n + 1) = (n + 1 : ℕ) * y n - ξ * y (n + 1) := by
  set x := algebraMap A B ξ
  have hpart (n : ℕ) : ∑ k ∈ range n, algebraMap A B (a k) * divPow x k ∈ span {x} ^ n := by
    simpa using h.sub_sum_range_mem n
  -- the partial sums are multiples of `ξ ^ (n + 1) / n!`
  have h1 (n : ℕ) : ∃ y : A, ∑ k ∈ range (n + 1), algebraMap A B (a k) * divPow x k =
      -(algebraMap A B y * (x * divPow x n)) := by
    induction n with
    | zero =>
      have h2 := hpart 1
      rw [sum_range_one] at h2
      obtain ⟨c, hc⟩ := dvd_of_mul_divPow_mem p h2
      exact ⟨-c, by rw [sum_range_one, hc, map_mul, map_neg]; ring⟩
    | succ n ih =>
      obtain ⟨y, hy⟩ := ih
      have h2 : ∑ k ∈ range (n + 1 + 1), algebraMap A B (a k) * divPow x k =
          algebraMap A B (a (n + 1) - (n + 1 : ℕ) * y) * divPow x (n + 1) := by
        rw [sum_range_succ, hy, ← succ_mul_divPow_succ, map_sub, map_mul, map_natCast]
        ring
      have h3 := hpart (n + 1 + 1)
      rw [h2] at h3
      obtain ⟨c, hc⟩ := dvd_of_mul_divPow_mem p h3
      exact ⟨-c, by rw [h2, hc, map_mul, map_neg]; ring⟩
  choose y hy using h1
  have h0 : a 0 = -(ξ * y 0) := by
    refine IsDivPowBase.injective p ξ (B := B) ?_
    have h2 := hy 0
    rw [sum_range_one, divPow_zero, mul_one, mul_one] at h2
    rw [h2, map_neg, map_mul, mul_comm]
  have h1 (n : ℕ) : a (n + 1) = (n + 1 : ℕ) * y n - ξ * y (n + 1) := by
    refine IsDivPowBase.injective p ξ (B := B) 
      (mul_right_cancel₀ (divPow_ne_zero (B := B) (ξ := ξ) p (n + 1)) ?_)
    have h2 := hy (n + 1)
    rw [sum_range_succ, hy n, ← succ_mul_divPow_succ] at h2
    rw [map_sub, map_mul, map_mul, map_natCast]
    linear_combination h2
  refine ⟨y, fun m ↦ ?_, h0, h1⟩
  -- `y` tends to `0`, by induction on the power of `p`
  have hstep (m n : ℕ) (h2 : (p : A) ^ m ∣ y (n + 1)) (h3 : (p : A) ^ (m + 1) ∣ a (n + 1))
      (h4 : (p : A) ^ (m + 1) ∣ (n + 1 : ℕ) * y n) : (p : A) ^ (m + 1) ∣ y (n + 1) := by
    obtain ⟨z, hz⟩ := h2
    have h5 : (p : A) ^ m * p ∣ (p : A) ^ m * (ξ * z) := by
      rw [← pow_succ, mul_left_comm, ← hz]
      have := dvd_sub h4 h3
      rwa [h1 n, sub_sub_cancel] at this
    rw [hz, pow_succ]
    exact mul_dvd_mul_left _ (IsDivPowBase.dvd_of_dvd_mul B (ξ := ξ) _
      (dvd_of_pow_mul_dvd_pow_mul (IsDivPowBase.injective p (B := B) ξ) m h5))
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨N, hN⟩ := eventually_atTop.1 (ih.and (ha (m + 1)))
    simp only [mem_span_singleton_pow] at hN ⊢
    -- the first index is a multiple of `p`
    have h2 : (p : A) ^ (m + 1) ∣ y (p * (N + 1)) := by
      obtain ⟨n, hn⟩ : ∃ n, p * (N + 1) = n + 1 :=
        Nat.exists_eq_succ_of_ne_zero (mul_ne_zero (NeZero.ne p) N.succ_ne_zero)
      have h3 : N + 1 ≤ n + 1 := hn ▸ Nat.le_mul_of_pos_left _ (NeZero.pos p)
      rw [hn]
      refine hstep m n (hN _ (by lia)).1 (hN _ (by lia)).2 ?_
      rw [← hn, Nat.cast_mul, pow_succ', mul_assoc]
      exact mul_dvd_mul_left _ ((hN n (by lia)).1.mul_left _)
    filter_upwards [eventually_ge_atTop (p * (N + 1))] with n hn
    induction n, hn using Nat.le_induction with
    | base => exact h2
    | succ n hn ih' =>
      have h3 : N + 1 ≤ p * (N + 1) := Nat.le_mul_of_pos_left _ (NeZero.pos p)
      exact hstep m n (hN _ (by lia)).1 (hN _ (by lia)).2 (ih'.mul_left _)

end Kernel

section Lift

variable {p B ξ} [IsDivPowBase p B ξ]

/-- Every element of the completion is, modulo `p ^ m`, a finite sum `∑ a_k ξ^k / k!`. -/
theorem HasDivPowSum.exists_eq_add_pow_mul [NeZero p] [IsAdicComplete (span {algebraMap A B ξ}) B]
    {a : ℕ → A} (ha : IsAdicNull (span {(p : A)}) a) {x : B} (hx : HasDivPowSum ξ a x) (m : ℕ) :
    ∃ n, ∃ y ∈ divPowCompletion p B ξ,
      x = ∑ k ∈ range n, algebraMap A B (a k) * divPow (algebraMap A B ξ) k + (p : B) ^ m * y := by
  obtain ⟨n, hn⟩ := eventually_atTop.1 (ha m)
  have h (k : ℕ) : ∃ b, (if k < n then 0 else a k) = (p : A) ^ m * b := by
    split_ifs with hk
    · exact ⟨0, (mul_zero _).symm⟩
    · exact mem_span_singleton_pow.1 (hn k (not_lt.1 hk))
  choose b hb using h
  obtain ⟨y, hy⟩ := exists_hasDivPowSum (B := B) ξ b
  refine ⟨n, y, ⟨b, fun l ↦ ?_, hy⟩, ?_⟩
  · filter_upwards [ha (m + l), eventually_ge_atTop n] with k h1 h2
    have h3 := hb k
    rw [ite_eq_right (not_lt.2 h2)] at h3
    rw [mem_span_singleton_pow, h3, pow_add] at h1
    exact mem_span_singleton_pow.2
      (dvd_of_pow_mul_dvd_pow_mul (IsDivPowBase.injective p (B := B) ξ) m h1)
  · have h1 : HasDivPowSum ξ (fun k ↦ if k < n then a k else 0)
        (∑ k ∈ range n, algebraMap A B (a k) * divPow (algebraMap A B ξ) k) := by
      have h2 := hasAdicSum_of_forall_eq_zero (I := span {algebraMap A B ξ}) (n := n)
        (b := fun k ↦ algebraMap A B (if k < n then a k else 0) * divPow (algebraMap A B ξ) k)
        fun k hk ↦ by rw [ite_eq_right (not_lt.2 hk), map_zero, zero_mul]
      rwa [sum_congr rfl fun k hk ↦ by rw [ite_eq_left (mem_range.1 hk)]] at h2
    have h2 := h1.add (hy.mul_left ((p : A) ^ m))
    rw [map_pow, map_natCast] at h2
    refine hx.unique ((congrArg (HasDivPowSum ξ · _) (funext fun k ↦ ?_)).mp h2)
    rw [← hb]
    split_ifs <;> simp

variable {S : Type*} [CommRing S]

/-- A homomorphism from the completion to a `p`-adically separated ring is determined by its values
on `A` and on the elements `ξ^n / n!`. -/
theorem divPowCompletion_ringHom_ext [NeZero p] [IsAdicComplete (span {algebraMap A B ξ}) B]
    [IsHausdorff (span {(p : S)}) S] {F G : divPowCompletion p B ξ →+* S}
    (h : ∀ a, F ⟨algebraMap A B a, algebraMap_mem_divPowCompletion a⟩ =
      G ⟨algebraMap A B a, algebraMap_mem_divPowCompletion a⟩)
    (h' : ∀ n, F ⟨divPow (algebraMap A B ξ) n, divPow_mem_divPowCompletion n⟩ =
      G ⟨divPow (algebraMap A B ξ) n, divPow_mem_divPowCompletion n⟩) : F = G := by
  refine RingHom.ext fun x ↦ sub_eq_zero.1
    (IsHausdorff.haus (I := span {(p : S)}) inferInstance _ fun m ↦ ?_)
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, sub_zero, mem_span_singleton_pow]
  obtain ⟨x, a, ha, hx⟩ := x
  obtain ⟨n, y, hy, hxy⟩ := hx.exists_eq_add_pow_mul ha m
  have h1 : (⟨x, a, ha, hx⟩ : divPowCompletion p B ξ) =
      ∑ k ∈ range n, ⟨algebraMap A B (a k), algebraMap_mem_divPowCompletion _⟩ *
        ⟨divPow (algebraMap A B ξ) k, divPow_mem_divPowCompletion k⟩ +
        (p : divPowCompletion p B ξ) ^ m * ⟨y, hy⟩ := Subtype.ext (by push_cast; exact hxy)
  rw [h1]
  simp only [map_add, map_sum, map_mul, map_pow, map_natCast, h, h', add_sub_add_left_eq_sub,
    ← mul_sub]
  exact dvd_mul_right _ _

/-- A homomorphism from the completion to a `p`-adically separated domain of characteristic `0` is
determined by its values on `A`. -/
theorem divPowCompletion_ringHom_ext' [NeZero p] [IsAdicComplete (span {algebraMap A B ξ}) B]
    [IsHausdorff (span {(p : S)}) S] [IsDomain S] [CharZero S]
    {F G : divPowCompletion p B ξ →+* S}
    (h : ∀ a, F ⟨algebraMap A B a, algebraMap_mem_divPowCompletion a⟩ =
      G ⟨algebraMap A B a, algebraMap_mem_divPowCompletion a⟩) : F = G := by
  refine divPowCompletion_ringHom_ext h fun n ↦ ?_
  refine mul_left_cancel₀ (Nat.cast_ne_zero (R := S).2 n.factorial_ne_zero) ?_
  have h1 : (n.factorial : divPowCompletion p B ξ) *
      ⟨divPow (algebraMap A B ξ) n, divPow_mem_divPowCompletion n⟩ =
        ⟨algebraMap A B (ξ ^ n), algebraMap_mem_divPowCompletion _⟩ :=
    Subtype.ext (by
      change (n.factorial : B) * divPow _ n = algebraMap A B (ξ ^ n)
      rw [factorial_mul_divPow, map_pow])
  rw [← map_natCast F, ← map_mul, h1, h, ← h1, map_mul, map_natCast, map_natCast]

variable [IsDomain B] {f : A →+* S} {s : ℕ → S}

/-- Let `s` be a sequence in `S` which satisfies the relations of the divided powers of `f ξ`. If
`∑ a_n ξ^n / n! = 0` in `B`, then `∑ f(a_n) s_n = 0` for the `p`-adic topology of `S`: by the
relations between the coefficients, the partial sums are `-f(y_n) f(ξ) s_n`. -/
theorem HasDivPowSum.hasAdicSum_of_zero [NeZero p] (hs1 : s 1 = f ξ)
    (hs : ∀ m n, s m * s n = (m + n).choose m * s (m + n)) (hs0 : s 0 = 1) {a : ℕ → A}
    (ha : IsAdicNull (span {(p : A)}) a) (h : HasDivPowSum ξ a (0 : B)) :
    HasAdicSum (span {(p : S)}) (fun n ↦ f (a n) * s n) 0 := by
  obtain ⟨y, hy, h0, h1⟩ := h.exists_isAdicNull_of_zero ha
  have hs' (n : ℕ) : ((n + 1 : ℕ) : S) * s (n + 1) = f ξ * s n := by
    have h2 := hs 1 n
    rw [hs1, Nat.choose_one_right, add_comm 1 n] at h2
    exact h2.symm
  have h2 (n : ℕ) : ∑ k ∈ range (n + 1), f (a k) * s k = -(f (y n) * (f ξ * s n)) := by
    induction n with
    | zero => rw [sum_range_one, h0, hs0, map_neg, map_mul]; ring
    | succ n ih =>
      rw [sum_range_succ, ih, ← hs', h1, map_sub, map_mul, map_mul, map_natCast]
      ring
  intro m
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hy m)
  filter_upwards [eventually_ge_atTop (N + 1)] with n hn
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := n) (by lia)
  rw [Nat.succ_eq_add_one, h2, zero_sub, neg_neg]
  refine Ideal.mul_mem_right _ _ (mem_span_singleton_pow.2 ?_)
  have h3 := map_dvd f (mem_span_singleton_pow.1 (hN n (by lia)))
  rwa [map_pow, map_natCast] at h3

omit [IsDomain B] [IsDivPowBase p B ξ] [Algebra A B] [Algebra ℚ B] [CommRing B] in
theorem isAdicNull_map_mul {a : ℕ → A} (ha : IsAdicNull (span {(p : A)}) a) :
    IsAdicNull (span {(p : S)}) fun n ↦ f (a n) * s n := by
  have hf : span {(p : A)} ≤ (span {(p : S)}).comap f :=
    span_singleton_le_iff_mem _ |>.2 (by simp)
  simpa only [mul_comm] using (ha.map f hf).mul_left s

theorem hasAdicSum_map_single {I : Ideal S} (n : ℕ) (c : A) :
    HasAdicSum I (fun k ↦ f ((Pi.single n c : ℕ → A) k) * s k) (f c * s n) := by
  have h := hasAdicSum_of_forall_eq_zero (I := I) (n := n + 1)
    (b := fun k ↦ f ((Pi.single n c : ℕ → A) k) * s k) fun k hk ↦ by
      rw [Pi.single_eq_of_ne (by lia), map_zero, zero_mul]
  rwa [sum_eq_single_of_mem n (self_mem_range_succ n) fun k _ hk ↦ by
    rw [Pi.single_eq_of_ne hk, map_zero, zero_mul], Pi.single_eq_same] at h

/-- The sum `∑ f(a_n) s_n` depends only on `x = ∑ a_n ξ^n / n!`. -/
theorem exists_forall_hasAdicSum [NeZero p] [IsAdicComplete (span {(p : S)}) S] (hs0 : s 0 = 1)
    (hs1 : s 1 = f ξ) (hs : ∀ m n, s m * s n = (m + n).choose m * s (m + n))
    (x : divPowCompletion p B ξ) : ∃ z : S, ∀ a : ℕ → A, IsAdicNull (span {(p : A)}) a →
      HasDivPowSum ξ a (x : B) → HasAdicSum (span {(p : S)}) (fun n ↦ f (a n) * s n) z := by
  obtain ⟨x, a, ha, hx⟩ := x
  obtain ⟨z, hz⟩ := (isAdicNull_map_mul (f := f) (s := s) ha).exists_hasAdicSum
  refine ⟨z, fun b hb hx' ↦ ?_⟩
  have h2 := (hx'.sub hx)
  rw [sub_self] at h2
  have h3 := (h2.hasAdicSum_of_zero hs1 hs hs0 (hb.sub ha)).add hz
  simpa [sub_mul] using h3

/-- The homomorphism `∑ a_n ξ^n / n! ↦ ∑ f(a_n) s_n` to a `p`-adically complete ring `S`, for a
homomorphism `f : A → S` and a sequence `s` which satisfies the relations of the divided powers of
`f ξ`. -/
noncomputable def divPowCompletionLift [NeZero p] [IsAdicComplete (span {(p : S)}) S]
    (f : A →+* S) (s : ℕ → S) (hs0 : s 0 = 1) (hs1 : s 1 = f ξ)
    (hs : ∀ m n, s m * s n = (m + n).choose m * s (m + n)) : divPowCompletion p B ξ →+* S :=
  have key := exists_forall_hasAdicSum hs0 hs1 hs
  { toFun x := (key x).choose
    map_one' := by
      have h := (key 1).choose_spec _ (isAdicNull_single 0 1)
        (by simpa using hasDivPowSum_single (B := B) (ξ := ξ) 0 1)
      have h1 := hasAdicSum_map_single (I := span {(p : S)}) (f := f) (s := s) 0 1
      rw [map_one, hs0, one_mul] at h1
      exact h.unique h1
    map_mul' x y := by
      obtain ⟨a, ha, hx⟩ := x.2
      obtain ⟨b, hb, hy⟩ := y.2
      have h := ((key x).choose_spec a ha hx).mul (isAdicNull_map_mul ha) (isAdicNull_map_mul hb)
        ((key y).choose_spec b hb hy)
      obtain ⟨c, hc⟩ : ∃ c : ℕ → A, c = fun n ↦
        ∑ ij ∈ antidiagonal n, (n.choose ij.1 : A) * (a ij.1 * b ij.2) := ⟨_, rfl⟩
      have hcn : IsAdicNull (span {(p : A)}) c := by
        refine (congrArg (IsAdicNull _) (funext fun n ↦ ?_)).mp
          (ha.sum_antidiagonal hb fun i j ↦ ((i + j).choose i : A))
        rw [hc]
        exact sum_congr rfl fun ij hij ↦ by rw [mem_antidiagonal.1 hij]
      refine ((key (x * y)).choose_spec c hcn (hc ▸ hx.mul hy)).unique ?_
      refine (congrArg (HasAdicSum _ · _) (funext fun n ↦ ?_)).mp h
      rw [hc, map_sum, sum_mul]
      refine sum_congr rfl fun ij hij ↦ ?_
      rw [mul_mul_mul_comm, hs, mem_antidiagonal.1 hij, map_mul, map_mul, map_natCast]
      ring
    map_zero' := by
      have h := (key 0).choose_spec _ (isAdicNull_single 0 0)
        (by simpa using hasDivPowSum_single (B := B) (ξ := ξ) 0 0)
      have h1 := hasAdicSum_map_single (I := span {(p : S)}) (f := f) (s := s) 0 0
      rw [map_zero, zero_mul] at h1
      exact h.unique h1
    map_add' x y := by
      obtain ⟨a, ha, hx⟩ := x.2
      obtain ⟨b, hb, hy⟩ := y.2
      refine ((key (x + y)).choose_spec _ (ha.add hb) (hx.add hy)).unique ?_
      simpa only [map_add, add_mul] using
        ((key x).choose_spec a ha hx).add ((key y).choose_spec b hb hy) }

section Values

variable [NeZero p] [IsAdicComplete (span {(p : S)}) S] (hs0 : s 0 = 1) (hs1 : s 1 = f ξ)
  (hs : ∀ m n, s m * s n = (m + n).choose m * s (m + n))

/-- The lift maps `∑ a_n ξ^n / n!` to `∑ f(a_n) s_n`. -/
theorem hasAdicSum_divPowCompletionLift {a : ℕ → A} (ha : IsAdicNull (span {(p : A)}) a)
    {x : divPowCompletion p B ξ} (hx : HasDivPowSum ξ a (x : B)) :
    HasAdicSum (span {(p : S)}) (fun n ↦ f (a n) * s n) (divPowCompletionLift f s hs0 hs1 hs x) :=
  (exists_forall_hasAdicSum hs0 hs1 hs x).choose_spec a ha hx

theorem divPowCompletionLift_mul_divPow (c : A) (n : ℕ) {x : divPowCompletion p B ξ}
    (hx : (x : B) = algebraMap A B c * divPow (algebraMap A B ξ) n) :
    divPowCompletionLift f s hs0 hs1 hs x = f c * s n :=
  (hasAdicSum_divPowCompletionLift hs0 hs1 hs (isAdicNull_single n c)
    (hx ▸ hasDivPowSum_single n c)).unique (hasAdicSum_map_single n c)

theorem divPowCompletionLift_algebraMap (a : A) : divPowCompletionLift f s hs0 hs1 hs
    (⟨algebraMap A B a, algebraMap_mem_divPowCompletion a⟩ : divPowCompletion p B ξ) = f a := by
  rw [divPowCompletionLift_mul_divPow hs0 hs1 hs a 0 (by simp), hs0, mul_one]

theorem divPowCompletionLift_divPow (n : ℕ) : divPowCompletionLift f s hs0 hs1 hs
    (⟨divPow (algebraMap A B ξ) n, divPow_mem_divPowCompletion n⟩ : divPowCompletion p B ξ) =
      s n := by
  rw [divPowCompletionLift_mul_divPow hs0 hs1 hs 1 n (by simp), map_one, one_mul]

end Values

variable (p B ξ) in
/-- **Universal property.** Let `S` be a `p`-adically complete ring, `J` an ideal of `S` with
divided powers `γ`, and `f : A → S` a homomorphism with `f ξ ∈ J`. Then `f` extends uniquely to a
homomorphism `divPowCompletion p B ξ → S` which maps `ξ^n / n!` to `γ_n (f ξ)`. -/
theorem existsUnique_ringHom_of_dividedPowers [NeZero p] [IsAdicComplete (span {(p : S)}) S]
    [IsAdicComplete (span {algebraMap A B ξ}) B] {J : Ideal S} (γ : DividedPowers J)
    (f : A →+* S) (hf : f ξ ∈ J) :
    ∃! F : divPowCompletion p B ξ →+* S,
      (∀ a, F ⟨algebraMap A B a, algebraMap_mem_divPowCompletion a⟩ = f a) ∧
      ∀ n, F ⟨divPow (algebraMap A B ξ) n, divPow_mem_divPowCompletion n⟩ = γ.dpow n (f ξ) := by
  have hs0 := γ.dpow_zero hf
  have hs1 := γ.dpow_one hf
  have hs (m n : ℕ) := γ.mul_dpow (m := m) (n := n) hf
  refine ⟨divPowCompletionLift f (γ.dpow · (f ξ)) hs0 hs1 hs,
    ⟨divPowCompletionLift_algebraMap hs0 hs1 hs, divPowCompletionLift_divPow hs0 hs1 hs⟩,
    fun G hG ↦ divPowCompletion_ringHom_ext (fun a ↦ ?_) fun n ↦ ?_⟩
  · rw [hG.1, divPowCompletionLift_algebraMap]
  · rw [hG.2, divPowCompletionLift_divPow]

end Lift

section DividedPowers

/-- In a `p`-adically complete ring, `p ^ n` is a multiple of `n!`. -/
theorem exists_factorial_mul_eq_pow [Fact p.Prime] {A : Type*} [CommRing A]
    [IsAdicComplete (span {(p : A)}) A] (n : ℕ) : ∃ c : A, (n.factorial : A) * c = (p : A) ^ n := by
  have hp : p.Prime := Fact.out
  obtain ⟨v, u, hu, huv⟩ := Nat.exists_eq_pow_mul_and_not_dvd n.factorial_ne_zero p hp.ne_one
  have hv : v ≤ n := by
    rcases eq_or_ne n 0 with rfl | hn
    · by_contra! h
      have h1 := huv ▸ dvd_mul_of_dvd_left (dvd_pow_self p h.ne') u
      exact hp.one_lt.not_ge (Nat.le_of_dvd one_pos h1)
    · refine le_trans ?_ (padicValNat_factorial_lt_of_ne_zero p hn).le
      exact (padicValNat_dvd_iff_le n.factorial_ne_zero).1 (huv ▸ dvd_mul_right _ _)
  have hu' : IsUnit (u : A) := by
    obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hu)
    have h1 := congrArg (Int.cast : ℤ → A) hab
    push_cast at h1
    refine isUnit_of_mul_isUnit_right (x := (b : A)) ?_
    have h2 := Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot (span {(p : A)})
      (mem_span_singleton_self _)) (-a)
    rwa [show (p : A) * -a + 1 = b * u by linear_combination -h1] at h2
  obtain ⟨w, hw⟩ := hu'
  refine ⟨(p : A) ^ (n - v) * ↑w⁻¹, ?_⟩
  rw [huv, Nat.cast_mul, Nat.cast_pow, ← hw, mul_mul_mul_comm, ← pow_add, Nat.add_sub_cancel' hv,
    Units.mul_inv, mul_one]

variable {p B ξ} [Fact p.Prime] [IsAdicComplete (span {(p : A)}) A]

/-- `(p z) ^ n / n!` is in the completion for every element `z` of the completion. -/
theorem divPow_natCast_mul_mem {z : B} (hz : z ∈ divPowCompletion p B ξ) (n : ℕ) :
    divPow ((p : B) * z) n ∈ divPowCompletion p B ξ := by
  obtain ⟨c, hc⟩ := exists_factorial_mul_eq_pow (p := p) (A := A) n
  have h1 : divPow (p : B) n = algebraMap A B c := by
    refine (isUnit_natCast_of_algebraRat n.factorial_ne_zero).mul_left_cancel ?_
    rw [factorial_mul_divPow, ← map_natCast (algebraMap A B) n.factorial, ← map_mul, hc, map_pow,
      map_natCast]
  rw [mul_comm, mul_divPow, h1]
  exact mul_mem (pow_mem hz n) (algebraMap_mem_divPowCompletion c)

variable [IsDivPowBase p B ξ] [IsAdicComplete (span {algebraMap A B ξ}) B]

/-- The divided powers of an element of the completion which is in the ideal generated by `ξ` in `B`
are in the completion. -/
theorem divPow_mem_of_mem_span {x : B} (hx : x ∈ divPowCompletion p B ξ)
    (hxξ : x ∈ span {algebraMap A B ξ}) (n : ℕ) : divPow x n ∈ divPowCompletion p B ξ := by
  -- the property is stable under addition and multiplication by elements of the completion
  have hadd {x y : B} (h1 : ∀ n, divPow x n ∈ divPowCompletion p B ξ)
      (h2 : ∀ n, divPow y n ∈ divPowCompletion p B ξ) (n : ℕ) :
      divPow (x + y) n ∈ divPowCompletion p B ξ := by
    rw [divPow_add]
    exact sum_mem fun k _ ↦ mul_mem (h1 _) (h2 _)
  have hmul (a : A) {x : B} (h : ∀ n, divPow x n ∈ divPowCompletion p B ξ) (n : ℕ) :
      divPow (algebraMap A B a * x) n ∈ divPowCompletion p B ξ := by
    rw [mul_divPow]
    exact mul_mem (pow_mem (algebraMap_mem_divPowCompletion a) n) (h n)
  have hsum (a : ℕ → A) (N : ℕ) : ∀ n, divPow (∑ k ∈ range N, algebraMap A B (a (k + 1)) *
      divPow (algebraMap A B ξ) (k + 1)) n ∈ divPowCompletion p B ξ := by
    induction N with
    | zero =>
      simpa using hmul 0 (divPow_mem_divPowCompletion (p := p) (B := B) (ξ := ξ))
    | succ N ih =>
      rw [sum_range_succ]
      refine hadd ih (hmul _ fun n ↦ ?_)
      rw [divPow_divPow _ _ N.succ_ne_zero]
      exact mul_mem (natCast_mem _ _) (divPow_mem_divPowCompletion _)
  obtain ⟨a, ha, hax⟩ := hx
  obtain ⟨N, y, hy, hxy⟩ := HasDivPowSum.exists_eq_add_pow_mul ha hax 1
  rw [pow_one] at hxy
  rw [hxy]
  refine hadd ?_ (divPow_natCast_mul_mem hy) n
  -- the constant term is a multiple of `ξ`
  have h0 : algebraMap A B (a 0) ∈ span {algebraMap A B ξ} := by
    have h1 := HasDivPowSum.sub_sum_range_mem hax 1
    rw [sum_range_one, divPow_zero, mul_one, pow_one] at h1
    simpa using sub_mem hxξ h1
  obtain ⟨c, hc⟩ := IsDivPowBase.dvd_of_mem_span p (a 0) h0
  cases N with
  | zero => simpa using hsum a 0
  | succ N =>
    rw [sum_range_succ', divPow_zero, mul_one, hc, mul_comm ξ c, map_mul]
    exact hadd (hsum a N) (hmul c divPow_mem_divPowCompletion)

variable (p B ξ) in
/-- The ideal of the elements of the completion which are multiples of `ξ` in `B`. -/
def divPowIdeal : Ideal (divPowCompletion p B ξ) :=
  (span {algebraMap A B ξ}).comap (divPowCompletion p B ξ).subtype

open Classical in
variable (p B ξ) in
/-- **Divided powers.** The maps `x ↦ x ^ n / n!` are divided powers on the ideal
`divPowIdeal p B ξ`. -/
noncomputable def divPowIdealDividedPowers : DividedPowers (divPowIdeal p B ξ) :=
  DividedPowers.ofInjective (divPowIdeal p B ξ) (span {algebraMap A B ξ})
    (divPowCompletion p B ξ).subtype Subtype.val_injective
    (DividedPowers.RatAlgebra.dividedPowers _)
    (le_antisymm map_comap_le ((span_singleton_le_iff_mem _).2 (Ideal.mem_map_of_mem _
      (x := (⟨algebraMap A B ξ, algebraMap_mem_divPowCompletion ξ⟩ : divPowCompletion p B ξ))
      (mem_span_singleton_self _))))
    fun n x hx ↦ by
      have hx' : (x : B) ∈ span {algebraMap A B ξ} := hx
      have h : divPow (x : B) n =
          (DividedPowers.RatAlgebra.dividedPowers (span {algebraMap A B ξ})).dpow n (x : B) := by
        rw [DividedPowers.RatAlgebra.dpow_eq_inv_fact_smul _ _ hx', Ring.inverse_eq_inv', divPow]
      refine ⟨⟨divPow (x : B) n, divPow_mem_of_mem_span x.2 hx' n⟩, fun hn ↦ ?_, h⟩
      change divPow (x : B) n ∈ span {algebraMap A B ξ}
      exact Ideal.pow_le_self hn (divPow_mem hx' n)

end DividedPowers

end TruthMines.Core.NumberTheory.PadicHodge
