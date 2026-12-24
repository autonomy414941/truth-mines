module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Module.Rat
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Filter.Finite
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.DividedPowers.RatAlgebra
public import Mathlib.RingTheory.Ideal.Maps
public import TruthMines.Core.NumberTheory.PadicHodge.AdicSum

/-!
# Series of divided powers with coefficients tending to zero

Let `A → B` be a homomorphism of rings, `B` a `ℚ`-algebra, and `ξ ∈ A`. Assume that `B` is
complete for the ideal `(ξ)`. Then every series `∑ a_n ξ^n / n!` with `a_n ∈ A` converges in `B`.
For a prime `p`, this file studies the subring `divPowCompletion p B ξ` of the sums for which the
coefficients `a_n` tend to `0` for the `p`-adic topology of `A`.

The example is `A = W(𝒪♭)`, `B = B_dR⁺` and `ξ` a generator of the kernel of Fontaine's map `θ`.
Then the ring is `A_cris`. The class `IsDivPowBase` lists the properties of this example which are
used, except for the completeness of `A` and `B`, which is assumed separately where it is needed.
They are verified in `CrystallineRing.lean`.

**Main results.** Let `A → B` and `ξ` satisfy `IsDivPowBase`, and let `B` be complete for `(ξ)`.
* `isHausdorff_divPowCompletion`: `divPowCompletion p B ξ` is separated for the `p`-adic topology.
* `isPrecomplete_divPowCompletion`: if moreover `A` is `p`-adically complete, then
  `divPowCompletion p B ξ` is `p`-adically complete. The hypothesis on `A` cannot be omitted: for
  `A = ℤ[T]`, `B = ℚ⟦T⟧` and `ξ = T`, the constant terms of the elements of this ring are integers.

Its divided powers and its universal property are in `DividedPowerUniversal.lean`.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque 223 (1994), 59–101, 2.2, 2.3 and
  4.1.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.PadicHodge

open Finset Filter Ideal

/-- Membership in a power of a principal ideal. -/
theorem mem_span_singleton_pow {R : Type*} [CommRing R] {x y : R} {m : ℕ} :
    x ∈ span {y} ^ m ↔ y ^ m ∣ x := by
  rw [span_singleton_pow, mem_span_singleton]

section DivPow

variable {B : Type*} [CommRing B] [Algebra ℚ B]

/-- The divided power `x ^ n / n!` in a `ℚ`-algebra. -/
noncomputable def divPow (x : B) (n : ℕ) : B := (n.factorial : ℚ)⁻¹ • x ^ n

theorem isUnit_natCast_of_algebraRat {n : ℕ} (hn : n ≠ 0) : IsUnit (n : B) := by
  simpa using (IsUnit.mk0 (n : ℚ) (Nat.cast_ne_zero.2 hn)).map (algebraMap ℚ B)

theorem factorial_mul_divPow (x : B) (n : ℕ) : (n.factorial : B) * divPow x n = x ^ n := by
  rw [divPow, mul_smul_comm, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero), one_smul]

@[simp] theorem divPow_zero (x : B) : divPow x 0 = 1 := by simp [divPow]

@[simp] theorem divPow_one (x : B) : divPow x 1 = x := by simp [divPow]

open Classical in
/-- `divPow` is the divided power structure of Mathlib on the ideal `⊤` of a `ℚ`-algebra. -/
theorem divPow_eq_dpow (x : B) (n : ℕ) :
    divPow x n = (DividedPowers.RatAlgebra.dividedPowers (⊤ : Ideal B)).dpow n x := by
  rw [DividedPowers.RatAlgebra.dpow_eq_inv_fact_smul _ _ Submodule.mem_top, Ring.inverse_eq_inv',
    divPow]

theorem divPow_mul (x : B) (m n : ℕ) :
    divPow x m * divPow x n = (m + n).choose m * divPow x (m + n) := by
  classical
  simp only [divPow_eq_dpow]
  exact DividedPowers.mul_dpow _ Submodule.mem_top

theorem divPow_add (x y : B) (n : ℕ) :
    divPow (x + y) n = ∑ k ∈ antidiagonal n, divPow x k.1 * divPow y k.2 := by
  classical
  simp only [divPow_eq_dpow]
  exact DividedPowers.dpow_add _ Submodule.mem_top Submodule.mem_top

theorem divPow_divPow (x : B) (m : ℕ) {n : ℕ} (hn : n ≠ 0) :
    divPow (divPow x n) m = Nat.uniformBell m n * divPow x (m * n) := by
  classical
  simp only [divPow_eq_dpow]
  exact DividedPowers.dpow_comp _ hn Submodule.mem_top

theorem succ_mul_divPow_succ (x : B) (n : ℕ) :
    ((n + 1 : ℕ) : B) * divPow x (n + 1) = x * divPow x n := by
  have h := divPow_mul x 1 n
  rw [divPow_one, Nat.choose_one_right, add_comm 1 n] at h
  exact h.symm

theorem mul_divPow (a x : B) (n : ℕ) : divPow (a * x) n = a ^ n * divPow x n := by
  rw [divPow, divPow, mul_pow, mul_smul_comm]

theorem map_divPow {B' : Type*} [CommRing B'] [Algebra ℚ B'] (f : B →+* B') (x : B) (n : ℕ) :
    f (divPow x n) = divPow (f x) n := by
  rw [divPow, divPow, map_rat_smul, map_pow]

theorem divPow_mem {I : Ideal B} {x : B} (hx : x ∈ I) (n : ℕ) : divPow x n ∈ I ^ n := by
  rw [divPow, Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hx n)

end DivPow

variable (p : ℕ) {A : Type*} (B : Type*) [CommRing A] [CommRing B] [Algebra A B] [Algebra ℚ B]
  (ξ : A)

variable {B} in
/-- `x` is the sum of the series `∑ a_n ξ^n / n!`, for the `ξ`-adic topology of `B`. -/
def HasDivPowSum (a : ℕ → A) (x : B) : Prop :=
  HasAdicSum (span {algebraMap A B ξ})
    (fun n ↦ algebraMap A B (a n) * divPow (algebraMap A B ξ) n) x

section Sum

variable {B ξ} {a b : ℕ → A} {x y : B}

theorem isAdicNull_mul_divPow (a : ℕ → A) : IsAdicNull (span {algebraMap A B ξ})
    fun n ↦ algebraMap A B (a n) * divPow (algebraMap A B ξ) n :=
  .of_forall_mem_pow fun n ↦
    Ideal.mul_mem_left _ _ (divPow_mem (mem_span_singleton_self _) n)

variable (ξ) in
/-- Every series `∑ a_n ξ^n / n!` converges. -/
theorem exists_hasDivPowSum [IsPrecomplete (span {algebraMap A B ξ}) B] (a : ℕ → A) :
    ∃ x : B, HasDivPowSum ξ a x := (isAdicNull_mul_divPow a).exists_hasAdicSum

theorem HasDivPowSum.unique [IsHausdorff (span {algebraMap A B ξ}) B] (hx : HasDivPowSum ξ a x)
    (hy : HasDivPowSum ξ a y) : x = y := HasAdicSum.unique hx hy

theorem HasDivPowSum.sub_sum_range_mem (hx : HasDivPowSum ξ a x) (n : ℕ) :
    x - ∑ k ∈ range n, algebraMap A B (a k) * divPow (algebraMap A B ξ) k ∈
      span {algebraMap A B ξ} ^ n :=
  HasAdicSum.sub_sum_range_mem hx fun k hk ↦ Ideal.pow_le_pow_right hk
    (Ideal.mul_mem_left _ _ (divPow_mem (mem_span_singleton_self _) k))

theorem HasDivPowSum.add (hx : HasDivPowSum ξ a x) (hy : HasDivPowSum ξ b y) :
    HasDivPowSum ξ (fun n ↦ a n + b n) (x + y) := by
  simpa only [HasDivPowSum, map_add, add_mul] using HasAdicSum.add hx hy

theorem HasDivPowSum.mul_left (hx : HasDivPowSum ξ a x) (c : A) :
    HasDivPowSum ξ (fun n ↦ c * a n) (algebraMap A B c * x) := by
  simpa only [HasDivPowSum, map_mul, mul_assoc] using HasAdicSum.mul_left hx (algebraMap A B c)

theorem HasDivPowSum.sub (hx : HasDivPowSum ξ a x) (hy : HasDivPowSum ξ b y) :
    HasDivPowSum ξ (fun n ↦ a n - b n) (x - y) := by
  simpa [sub_eq_add_neg] using hx.add (hy.mul_left (-1))

/-- The product of two series, by the formula
`ξ^i / i! · ξ^j / j! = (i + j choose i) ξ^(i + j) / (i + j)!`. -/
theorem HasDivPowSum.mul (hx : HasDivPowSum ξ a x) (hy : HasDivPowSum ξ b y) :
    HasDivPowSum ξ (fun n ↦ ∑ ij ∈ antidiagonal n, (n.choose ij.1 : A) * (a ij.1 * b ij.2))
      (x * y) := by
  have h := HasAdicSum.mul (isAdicNull_mul_divPow a) (isAdicNull_mul_divPow b) hx hy
  refine (congrArg (HasAdicSum _ · (x * y)) (funext fun n ↦ ?_)).mp h
  rw [map_sum, sum_mul]
  refine sum_congr rfl fun ij hij ↦ ?_
  rw [mul_mul_mul_comm, divPow_mul, mem_antidiagonal.1 hij, map_mul, map_mul, map_natCast]
  ring

theorem hasDivPowSum_single (n : ℕ) (c : A) : HasDivPowSum ξ (Pi.single n c)
    (algebraMap A B c * divPow (algebraMap A B ξ) n) := by
  have h : ∀ k ≥ n + 1, algebraMap A B ((Pi.single n c : ℕ → A) k) * divPow (algebraMap A B ξ) k =
      0 := fun k hk ↦ by rw [Pi.single_eq_of_ne (by lia), map_zero, zero_mul]
  have h1 := hasAdicSum_of_forall_eq_zero (I := span {algebraMap A B ξ}) h
  rwa [sum_eq_single_of_mem n (self_mem_range_succ n) fun k _ hk ↦ by
    rw [Pi.single_eq_of_ne hk, map_zero, zero_mul], Pi.single_eq_same] at h1

theorem hasDivPowSum_zero : HasDivPowSum ξ (fun _ ↦ 0 : ℕ → A) (0 : B) := by
  have h := hasDivPowSum_single (B := B) (ξ := ξ) 0 0
  rwa [Pi.single_zero, map_zero, zero_mul] at h

end Sum

/-- The subring of `B` of the elements `∑ a_n ξ^n / n!`, where `a_n ∈ A` tends to `0` for the
`p`-adic topology. -/
def divPowCompletion : Subring B where
  carrier := {x | ∃ a : ℕ → A, IsAdicNull (span {(p : A)}) a ∧ HasDivPowSum ξ a x}
  mul_mem' := by
    rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
    refine ⟨_, ?_, hx.mul hy⟩
    refine (congrArg (IsAdicNull _) (funext fun n ↦ sum_congr rfl fun ij hij ↦ ?_)).mp
      (ha.sum_antidiagonal hb fun i j ↦ ((i + j).choose i : A))
    rw [mem_antidiagonal.1 hij]
  one_mem' := ⟨Pi.single 0 1, isAdicNull_single 0 1, by
    simpa using hasDivPowSum_single (B := B) (ξ := ξ) 0 1⟩
  add_mem' := by
    rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
    exact ⟨_, ha.add hb, hx.add hy⟩
  zero_mem' := ⟨Pi.single 0 0, isAdicNull_single 0 0, by
    simpa using hasDivPowSum_single (B := B) (ξ := ξ) 0 0⟩
  neg_mem' := by
    rintro x ⟨a, ha, hx⟩
    exact ⟨_, ha.mul_left fun _ ↦ -1, by simpa using hx.mul_left (-1)⟩

/-- The properties of `A → B` and `ξ` which are used to study `divPowCompletion p B ξ`. They hold
for `W(𝒪♭) → B_dR⁺` and a generator `ξ` of the kernel of `θ` (`isDivPowBase_xi`). -/
class IsDivPowBase : Prop where
  /-- `A` is a subring of `B`. -/
  injective : Function.Injective (algebraMap A B)
  /-- `ξ B ∩ A = ξ A`. -/
  dvd_of_mem_span : ∀ a : A, algebraMap A B a ∈ span {algebraMap A B ξ} → ξ ∣ a
  /-- `ξ` is not a zero divisor modulo `p`. -/
  dvd_of_dvd_mul : ∀ a : A, (p : A) ∣ ξ * a → (p : A) ∣ a
  /-- The image of `A` in `B / (ξ) ^ k` is separated for the `p`-adic topology. More precisely, no
  nonzero element of `B / (ξ) ^ k` is in `p ^ m A` for every `m`. -/
  mem_span_pow : ∀ (k : ℕ) (y : B), (∀ m : ℕ, ∃ a : A, y - (p : B) ^ m * algebraMap A B a ∈
    span {algebraMap A B ξ} ^ k) → y ∈ span {algebraMap A B ξ} ^ k
  /-- `ξ` is not zero. -/
  ne_zero : ξ ≠ 0

section Functoriality

variable {p B ξ} {A' B' : Type*} [CommRing A'] [CommRing B'] [Algebra A' B'] [Algebra ℚ B']

/-- A map of pairs `(A, B) → (A', B')` which maps `ξ` to a multiple of `ξ'` maps the completion for
`ξ` to the completion for `ξ'`. -/
theorem map_mem_divPowCompletion (f : A →+* A') (F : B →+* B')
    (hF : ∀ a, F (algebraMap A B a) = algebraMap A' B' (f a)) {ξ' : A'} (hξ : ξ' ∣ f ξ) {x : B}
    (hx : x ∈ divPowCompletion p B ξ) : F x ∈ divPowCompletion p B' ξ' := by
  obtain ⟨u, hu⟩ := hξ
  obtain ⟨a, ha, hax⟩ := hx
  have hf : span {(p : A)} ≤ (span {(p : A')}).comap f :=
    (span_singleton_le_iff_mem _).2 (by simp)
  have hF' : span {algebraMap A B ξ} ≤ (span {algebraMap A' B' ξ'}).comap F := by
    rw [span_singleton_le_iff_mem, Ideal.mem_comap, hF, hu, map_mul]
    exact Ideal.mul_mem_right _ _ (mem_span_singleton_self _)
  refine ⟨fun n ↦ u ^ n * f (a n), (ha.map f hf).mul_left _, ?_⟩
  refine (congrArg (HasAdicSum _ · _) (funext fun n ↦ ?_)).mp (HasAdicSum.map hax F hF')
  rw [map_mul, map_divPow, hF, hF, hu, mul_comm ξ' u, map_mul, mul_divPow, map_mul, map_pow]
  ring

end Functoriality

section Torsion

variable {p B}

/-- A subring of a `ℚ`-algebra has no `p`-torsion. -/
theorem eq_of_pow_mul_eq [NeZero p] (hinj : Function.Injective (algebraMap A B)) (m : ℕ) {x y : A}
    (h : (p : A) ^ m * x = (p : A) ^ m * y) : x = y := by
  refine hinj ?_
  have h1 := congrArg (algebraMap A B) h
  simp only [map_mul, map_pow, map_natCast] at h1
  exact ((isUnit_natCast_of_algebraRat (NeZero.ne p)).pow m).mul_left_cancel h1

/-- Cancellation of a power of `p` in a divisibility. -/
theorem dvd_of_pow_mul_dvd_pow_mul [NeZero p] (hinj : Function.Injective (algebraMap A B)) (m : ℕ)
    {x y : A} (h : (p : A) ^ m * x ∣ (p : A) ^ m * y) : x ∣ y := by
  obtain ⟨z, hz⟩ := h
  exact ⟨z, eq_of_pow_mul_eq hinj m (by rw [hz, mul_assoc])⟩

end Torsion

section Completeness

variable {p B ξ}

theorem algebraMap_mem_divPowCompletion (a : A) : algebraMap A B a ∈ divPowCompletion p B ξ :=
  ⟨Pi.single 0 a, isAdicNull_single 0 a, by simpa using hasDivPowSum_single (B := B) (ξ := ξ) 0 a⟩

theorem divPow_mem_divPowCompletion (n : ℕ) :
    divPow (algebraMap A B ξ) n ∈ divPowCompletion p B ξ :=
  ⟨Pi.single n 1, isAdicNull_single n 1, by simpa using hasDivPowSum_single (B := B) (ξ := ξ) n 1⟩

/-- For a series `x = ∑ a_n ξ^n / n!`, the element `k! x` is in `A + (ξ) ^ k`. -/
theorem HasDivPowSum.factorial_mul_sub_mem {a : ℕ → A} {x : B} (hx : HasDivPowSum ξ a x) (k : ℕ) :
    ∃ c : A, (k.factorial : B) * x - algebraMap A B c ∈ span {algebraMap A B ξ} ^ k := by
  refine ⟨∑ n ∈ range k, a n * ((k.factorial / n.factorial : ℕ) * ξ ^ n), ?_⟩
  have h := Ideal.mul_mem_left _ (k.factorial : B) (hx.sub_sum_range_mem k)
  rw [mul_sub, mul_sum] at h
  refine (congrArg (fun z ↦ (k.factorial : B) * x - z ∈ _) ?_).mp h
  rw [map_sum]
  refine sum_congr rfl fun n hn ↦ ?_
  have h1 : (k.factorial : B) = (k.factorial / n.factorial : ℕ) * (n.factorial : B) := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel (Nat.factorial_dvd_factorial (mem_range.1 hn).le)]
  rw [map_mul, map_mul, map_pow, map_natCast, mul_left_comm, h1, mul_assoc, factorial_mul_divPow]

variable [IsDivPowBase p B ξ]

/-- An element of `B` which is in `p ^ m R + (ξ) ^ k` for every `m`, where `R` is the completion, is
in `(ξ) ^ k`. -/
theorem mem_span_pow_of_forall_exists_mem {k : ℕ} {x : B}
    (h : ∀ m : ℕ, ∃ y ∈ divPowCompletion p B ξ,
      x - (p : B) ^ m * y ∈ span {algebraMap A B ξ} ^ k) : x ∈ span {algebraMap A B ξ} ^ k := by
  refine (Ideal.unit_mul_mem_iff_mem _ (isUnit_natCast_of_algebraRat k.factorial_ne_zero)).1
    (IsDivPowBase.mem_span_pow (p := p) k _ fun m ↦ ?_)
  obtain ⟨y, ⟨a, -, hy⟩, hxy⟩ := h m
  obtain ⟨c, hc⟩ := hy.factorial_mul_sub_mem k
  refine ⟨c, ?_⟩
  have h2 := add_mem (Ideal.mul_mem_left _ (k.factorial : B) hxy)
    (Ideal.mul_mem_left _ ((p : B) ^ m) hc)
  refine (congrArg (· ∈ _) ?_).mp h2
  ring

/-- If a series of elements of the completion converges `p`-adically in the completion and
`ξ`-adically in `B`, then the two sums are equal. -/
theorem HasAdicSum.eq_of_divPowCompletion [IsHausdorff (span {algebraMap A B ξ}) B]
    {b : ℕ → divPowCompletion p B ξ} {x : divPowCompletion p B ξ} {y : B}
    (hx : HasAdicSum (span {(p : divPowCompletion p B ξ)}) b x)
    (hy : HasAdicSum (span {algebraMap A B ξ}) (fun n ↦ (b n : B)) y) : (x : B) = y := by
  refine sub_eq_zero.1 (IsHausdorff.haus (I := span {algebraMap A B ξ}) inferInstance _ fun k ↦ ?_)
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, sub_zero]
  refine mem_span_pow_of_forall_exists_mem (p := p) fun m ↦ ?_
  obtain ⟨n, h1, h2⟩ := ((hx m).and (hy k)).exists
  obtain ⟨z, hz⟩ := mem_span_singleton_pow.1 h1
  refine ⟨z, z.2, ?_⟩
  have h3 := congrArg Subtype.val hz
  push_cast at h3
  rw [← h3]
  refine (congrArg (· ∈ _) ?_).mp (neg_mem h2)
  ring

/-- The ring `divPowCompletion p B ξ` is separated for the `p`-adic topology. -/
theorem isHausdorff_divPowCompletion [IsHausdorff (span {algebraMap A B ξ}) B] :
    IsHausdorff (span {(p : divPowCompletion p B ξ)}) (divPowCompletion p B ξ) := by
  refine ⟨fun x hx ↦ Subtype.ext ?_⟩
  refine IsHausdorff.haus (I := span {algebraMap A B ξ}) inferInstance (x : B) fun k ↦ ?_
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, sub_zero]
  refine mem_span_pow_of_forall_exists_mem (p := p) fun m ↦ ?_
  have h1 := hx m
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, sub_zero, mem_span_singleton_pow] at h1
  obtain ⟨y, rfl⟩ := h1
  exact ⟨y, y.2, by push_cast; rw [sub_self]; exact zero_mem _⟩

variable (p B ξ) in
/-- The ring `divPowCompletion p B ξ` is complete for the `p`-adic topology. The coefficients of the
limit are the `p`-adic limits of the coefficients. -/
theorem isPrecomplete_divPowCompletion [NeZero p] [IsAdicComplete (span {(p : A)}) A]
    [IsAdicComplete (span {algebraMap A B ξ}) B] :
    IsPrecomplete (span {(p : divPowCompletion p B ξ)}) (divPowCompletion p B ξ) := by
  refine ⟨fun f hf ↦ ?_⟩
  -- the differences of consecutive terms
  have h1 (m : ℕ) : ∃ (y : B) (a : ℕ → A), IsAdicNull (span {(p : A)}) a ∧ HasDivPowSum ξ a y ∧
      (f (m + 1) : B) = f m + (p : B) ^ m * y := by
    have h := (hf m.le_succ).symm
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, mem_span_singleton_pow] at h
    obtain ⟨⟨y, a, ha, hya⟩, hy⟩ := h
    exact ⟨y, a, ha, hya, by simpa [sub_eq_iff_eq_add'] using congrArg Subtype.val hy⟩
  choose y a ha hya hy using h1
  have hsum (m : ℕ) : HasDivPowSum ξ (fun n ↦ ∑ j ∈ range m, (p : A) ^ j * a j n)
      ((f m : B) - f 0) := by
    induction m with
    | zero => simpa using hasDivPowSum_zero (B := B) (ξ := ξ)
    | succ m ih =>
      have h := ih.add ((hya m).mul_left ((p : A) ^ m))
      simp only [sum_range_succ]
      rwa [map_pow, map_natCast, sub_add_eq_add_sub, ← hy] at h
  -- the coefficients of the limit
  have h2 (n : ℕ) : ∃ c, HasAdicSum (span {(p : A)}) (fun m ↦ (p : A) ^ m * a m n) c :=
    IsAdicNull.exists_hasAdicSum (.of_forall_mem_pow fun m ↦
      mem_span_singleton_pow.2 (dvd_mul_right _ _))
  choose c hc using h2
  have h3 (m n : ℕ) : ∃ d, c n - ∑ j ∈ range m, (p : A) ^ j * a j n = (p : A) ^ m * d :=
    mem_span_singleton_pow.1 ((hc n).sub_sum_range_mem fun k hk ↦
      mem_span_singleton_pow.2 ((pow_dvd_pow _ hk).mul_right _))
  choose d hd using h3
  have hsumnull (m l : ℕ) :
      ∀ᶠ n in atTop, (p : A) ^ l ∣ ∑ j ∈ range m, (p : A) ^ j * a j n := by
    have h : ∀ᶠ n in atTop, ∀ j ∈ range m, a j n ∈ span {(p : A)} ^ l :=
      (eventually_all_finset _).2 fun j _ ↦ ha j l
    exact h.mono fun n hn ↦ dvd_sum fun j hj ↦ (mem_span_singleton_pow.1 (hn j hj)).mul_left _
  have hcnull (l : ℕ) : ∀ᶠ n in atTop, (p : A) ^ l ∣ c n := (hsumnull l l).mono fun n hn ↦ by
    rw [← sub_add_cancel (c n), hd]
    exact dvd_add (dvd_mul_right _ _) hn
  have hdnull (m : ℕ) : IsAdicNull (span {(p : A)}) (d m) := fun l ↦ by
    filter_upwards [hcnull (m + l), hsumnull m (m + l)] with n h4 h5
    have h6 := dvd_sub h4 h5
    rw [hd, pow_add] at h6
    exact mem_span_singleton_pow.2
      (dvd_of_pow_mul_dvd_pow_mul (IsDivPowBase.injective p (B := B) ξ) m h6)
  obtain ⟨z, hz⟩ := exists_hasDivPowSum (B := B) ξ c
  let L : divPowCompletion p B ξ :=
    f 0 + ⟨z, c, fun l ↦ (hcnull l).mono fun n hn ↦ mem_span_singleton_pow.2 hn, hz⟩
  refine ⟨L, fun m ↦ ?_⟩
  obtain ⟨w, hw⟩ := exists_hasDivPowSum (B := B) ξ (d m)
  have h7 : z - ((f m : B) - f 0) = algebraMap A B ((p : A) ^ m) * w := by
    refine (hz.sub (hsum m)).unique ?_
    simpa only [hd] using hw.mul_left ((p : A) ^ m)
  refine SModEq.symm ?_
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, mem_span_singleton_pow]
  refine ⟨⟨w, d m, hdnull m, hw⟩, Subtype.ext ?_⟩
  rw [map_pow, map_natCast] at h7
  push_cast
  rw [← h7]
  simp only [L]
  push_cast
  ring

end Completeness

end TruthMines.Core.NumberTheory.PadicHodge
