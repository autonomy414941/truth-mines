module

public import TruthMines.Results.DavenportConstantHomocyclicBounds.Defs
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Olson's Prime-Power Group-Ring Barrier for Davenport's Constant

This module proves Olson's 1969 prime-power theorem in pure-kernel Lean 4 via the nilpotent
augmentation filtration of the characteristic-`p` finite convolution algebra `(G → ZMod p)`:

* `everySeqHasNonemptyZeroSum_prime_pow`: every sequence of length `r * (p ^ k - 1) + 1` over
  `HomocyclicGroup (p ^ k) r` (`p` prime, `1 ≤ k`, `1 ≤ r`) admits a nonempty zero-sum
  subsequence (`D(C_{p^k}^r) ≤ r * (p ^ k - 1) + 1`).
* `vanEmdeBoasKruyswijkAt_isPrimePow`: the 1969 van Emde Boas–Kruyswijk conjecture holds
  unconditionally whenever `IsPrimePow n` and `1 ≤ r`.
* `exists_coprime_factors_of_not_isPrimePow` & `primePowerBarrier_of_counterexample`: any
  counterexample exponent `n ≥ 2` to the van Emde Boas–Kruyswijk conjecture fails to be a prime
  power and therefore admits a nontrivial coprime factorization `n = P * Q` with `1 < P`, `1 < Q`,
  and `Nat.Coprime P Q`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.DavenportConstantHomocyclicBounds

open scoped BigOperators

/-! ## Finite Characteristic-`p` Group Convolution Algebra -/

/-- The finite group algebra `(G → ZMod p)` equipped with additive convolution. -/
@[ext]
structure GroupRingFp (p : ℕ) (G : Type*) where
  coeff : G → ZMod p

namespace GroupRingFp

instance {p : ℕ} {G : Type*} : Zero (GroupRingFp p G) := ⟨⟨fun _ => 0⟩⟩
instance {p : ℕ} {G : Type*} [Zero G] [DecidableEq G] : One (GroupRingFp p G) :=
  ⟨⟨fun z => if z = 0 then 1 else 0⟩⟩
instance {p : ℕ} {G : Type*} : Add (GroupRingFp p G) :=
  ⟨fun a b => ⟨fun z => a.coeff z + b.coeff z⟩⟩
instance {p : ℕ} {G : Type*} : Neg (GroupRingFp p G) :=
  ⟨fun a => ⟨fun z => -a.coeff z⟩⟩
instance {p : ℕ} {G : Type*} : Sub (GroupRingFp p G) :=
  ⟨fun a b => ⟨fun z => a.coeff z - b.coeff z⟩⟩
instance {p : ℕ} {G : Type*} [AddCommGroup G] [Fintype G] : Mul (GroupRingFp p G) :=
  ⟨fun a b => ⟨fun z => ∑ x : G, a.coeff x * b.coeff (z - x)⟩⟩

@[simp] theorem zero_coeff {p : ℕ} {G : Type*} (z : G) :
    (0 : GroupRingFp p G).coeff z = 0 := rfl
@[simp] theorem one_coeff {p : ℕ} {G : Type*} [Zero G] [DecidableEq G] (z : G) :
    (1 : GroupRingFp p G).coeff z = if z = 0 then 1 else 0 := rfl
@[simp] theorem add_coeff {p : ℕ} {G : Type*} (a b : GroupRingFp p G) (z : G) :
    (a + b).coeff z = a.coeff z + b.coeff z := rfl
@[simp] theorem neg_coeff {p : ℕ} {G : Type*} (a : GroupRingFp p G) (z : G) :
    (-a).coeff z = -a.coeff z := rfl
@[simp] theorem sub_coeff {p : ℕ} {G : Type*} (a b : GroupRingFp p G) (z : G) :
    (a - b).coeff z = a.coeff z - b.coeff z := rfl
@[simp] theorem mul_coeff {p : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]
    (a b : GroupRingFp p G) (z : G) :
    (a * b).coeff z = ∑ x : G, a.coeff x * b.coeff (z - x) := rfl

instance {p : ℕ} {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] :
    CommRing (GroupRingFp p G) where
  add := (· + ·)
  add_assoc a b c := by ext z; exact add_assoc _ _ _
  zero := 0
  zero_add a := by ext z; exact zero_add _
  add_zero a := by ext z; exact add_zero _
  nsmul := nsmulRec
  neg := Neg.neg
  sub := Sub.sub
  sub_eq_add_neg a b := by ext z; exact sub_eq_add_neg _ _
  zsmul := zsmulRec
  neg_add_cancel a := by ext z; exact neg_add_cancel _
  add_comm a b := by ext z; exact add_comm _ _
  mul := (· * ·)
  left_distrib a b c := by
    ext z
    simp [mul_add, Finset.sum_add_distrib]
  right_distrib a b c := by
    ext z
    simp [add_mul, Finset.sum_add_distrib]
  zero_mul a := by ext z; simp
  mul_zero a := by ext z; simp
  mul_assoc a b c := by
    ext z
    simp only [mul_coeff, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Equiv.sum_comp (Equiv.addLeft x)]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp [Equiv.addLeft, mul_assoc, sub_add_eq_sub_sub]
  one := 1
  one_mul a := by
    ext z
    simp
  mul_one a := by
    ext z
    have h : (∑ x : G, a.coeff x * (if z - x = 0 then (1 : ZMod p) else 0)) =
        ∑ x : G, (if x = z then a.coeff x else 0) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hxz : x = z
      · subst hxz; simp
      · have hsub : z - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxz)
        simp [hxz, hsub]
    simpa using h
  mul_comm a b := by
    ext z
    simp only [mul_coeff]
    rw [← Equiv.sum_comp (Equiv.subLeft z)]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp [Equiv.subLeft, mul_comm]

theorem natCast_coeff {p : ℕ} {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] :
    ∀ (n : ℕ) (z : G), ((n : GroupRingFp p G)).coeff z = if z = 0 then (n : ZMod p) else 0
  | 0, z => by simp
  | n + 1, z => by
      rw [Nat.cast_succ, add_coeff, natCast_coeff n z, one_coeff]
      by_cases hz : z = 0 <;> simp [hz]

instance {p : ℕ} {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fact p.Prime] :
    CharP (GroupRingFp p G) p where
  cast_eq_zero_iff n := by
    constructor
    · intro h
      have h0 : ((n : GroupRingFp p G)).coeff 0 = 0 := by rw [h]; rfl
      simp only [natCast_coeff, ↓reduceIte] at h0
      exact (ZMod.natCast_eq_zero_iff n p).mp h0
    · intro hdiv
      ext z
      rw [natCast_coeff, zero_coeff]
      have hz0 : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hdiv
      simp [hz0]

/-- Point-mass basis element `δ_g` in `(G → ZMod p)`. -/
def delta (p : ℕ) {G : Type*} [DecidableEq G] (g : G) : GroupRingFp p G :=
  ⟨fun z => if z = g then 1 else 0⟩

@[simp]
theorem delta_coeff {p : ℕ} {G : Type*} [DecidableEq G] (g z : G) :
    (delta p g).coeff z = if z = g then 1 else 0 := rfl

@[simp]
theorem delta_zero {p : ℕ} {G : Type*} [Zero G] [DecidableEq G] :
    delta p (0 : G) = 1 := rfl

theorem delta_mul {p : ℕ} {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (g h : G) :
    delta p g * delta p h = delta p (g + h) := by
  ext z
  simp only [mul_coeff, delta_coeff]
  rw [Finset.sum_eq_single g]
  · by_cases hzg : z = g + h
    · subst hzg; simp
    · have hneq : z - g ≠ h := by
        intro heq
        apply hzg
        rw [← heq, add_comm, sub_add_cancel]
      simp [hzg, hneq]
  · intro x _ hxg
    simp [hxg]
  · intro hg
    exact absurd (Finset.mem_univ g) hg

theorem delta_pow {p : ℕ} {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (g : G) :
    ∀ m : ℕ, (delta p g) ^ m = delta p (m • g)
  | 0 => by simp
  | m + 1 => by
      rw [pow_succ, delta_pow g m, delta_mul, succ_nsmul]

/-- Scalar multiplication by `c : ZMod p` on `GroupRingFp p G`. -/
def smulFp {p : ℕ} {G : Type*} (c : ZMod p) (a : GroupRingFp p G) : GroupRingFp p G :=
  ⟨fun z => c * a.coeff z⟩

@[simp]
theorem smulFp_coeff {p : ℕ} {G : Type*} (c : ZMod p) (a : GroupRingFp p G) (z : G) :
    (smulFp c a).coeff z = c * a.coeff z := rfl

@[simp]
theorem smulFp_one {p : ℕ} {G : Type*} (a : GroupRingFp p G) : smulFp 1 a = a := by
  ext z; simp

@[simp]
theorem smulFp_zero_right {p : ℕ} {G : Type*} (c : ZMod p) :
    smulFp c (0 : GroupRingFp p G) = 0 := by
  ext z; simp

theorem smulFp_mul_smulFp {p : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]
    (c d : ZMod p) (a b : GroupRingFp p G) :
    smulFp c a * smulFp d b = smulFp (c * d) (a * b) := by
  ext z
  simp only [mul_coeff, smulFp_coeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

end GroupRingFp

/-! ## Nilpotent Augmentation Filtration on `HomocyclicGroup (p ^ k) r` -/

section PrimePowerProof

theorem mul_delta_coeff {p : ℕ} {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (a : GroupRingFp p G) (v z : G) :
    (a * GroupRingFp.delta p v).coeff z = a.coeff (z - v) := by
  simp only [GroupRingFp.mul_coeff, GroupRingFp.delta_coeff]
  have h : (∑ x : G, a.coeff x * (if z - x = v then (1 : ZMod p) else 0)) =
      ∑ x : G, (if x = z - v then a.coeff x else 0) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x = z - v
    · subst hx; simp
    · have hneq : z - x ≠ v := by
        intro heq
        apply hx
        rw [← heq, sub_sub_cancel]
      simp [hx, hneq]
  simpa using h

/-- Inductive support-and-constant-term invariant for `∏ i, (1 - δ_{S i})`: every nonzero
coefficient at `z ≠ 0` is realized as a nonempty subsequence sum of `S`, while the coefficient
at `0` remains `1` whenever `S` is zero-sumfree. -/
theorem prod_one_sub_delta_zero_sumfree_invariant {p : ℕ} {G : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] :
    ∀ {len : ℕ} (S : IndexedSeq G len), IsZeroSumFree S →
      ((∏ i : Fin len, ((1 : GroupRingFp p G) - GroupRingFp.delta p (S i))).coeff 0 = 1) ∧
      (∀ z : G, z ≠ 0 →
        (∏ i : Fin len, ((1 : GroupRingFp p G) - GroupRingFp.delta p (S i))).coeff z ≠ 0 →
        ∃ I : Finset (Fin len), I.Nonempty ∧ subseqSum S I = z)
  | 0, S, _ => by
      refine ⟨by simp, ?_⟩
      intro z hz hcoeff
      simp [hz] at hcoeff
  | m + 1, S, hS => by
      let Sprev : IndexedSeq G m := fun i => S (Fin.castSucc i)
      have hSprev : IsZeroSumFree Sprev :=
        isZeroSumFree_comp_injective hS (Fin.castSucc_injective m)
      rcases prod_one_sub_delta_zero_sumfree_invariant Sprev hSprev with ⟨h0, hsupp⟩
      let A : GroupRingFp p G :=
        ∏ i : Fin m, ((1 : GroupRingFp p G) - GroupRingFp.delta p (Sprev i))
      let v : G := S (Fin.last m)
      have hprod :
          (∏ i : Fin (m + 1), ((1 : GroupRingFp p G) - GroupRingFp.delta p (S i))) =
            A * (1 - GroupRingFp.delta p v) := by
        simpa [A, Sprev, v] using
          (Fin.prod_univ_castSucc fun i : Fin (m + 1) =>
            ((1 : GroupRingFp p G) - GroupRingFp.delta p (S i)))
      have hv_ne : v ≠ 0 := by
        have hsing := hS {Fin.last m} (Finset.singleton_nonempty _)
        simpa [v] using hsing
      have hA_neg_v : A.coeff (-v) = 0 := by
        by_contra hne
        have hneg_ne : -v ≠ 0 := neg_ne_zero.mpr hv_ne
        rcases hsupp (-v) hneg_ne hne with ⟨Iprev, _, hsum_prev⟩
        let Ifull : Finset (Fin (m + 1)) :=
          insert (Fin.last m) (Iprev.map ⟨Fin.castSucc, Fin.castSucc_injective m⟩)
        have hnotmem : Fin.last m ∉ Iprev.map ⟨Fin.castSucc, Fin.castSucc_injective m⟩ := by
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
          intro i _ heq
          exact Fin.castSucc_ne_last i heq
        have hsum_full : subseqSum S Ifull = 0 := by
          simp only [Ifull, subseqSum, Finset.sum_insert hnotmem, Finset.sum_map,
            Function.Embedding.coeFn_mk]
          change v + subseqSum Sprev Iprev = 0
          rw [hsum_prev, add_neg_cancel]
        exact hS Ifull (Finset.insert_nonempty _ _) hsum_full
      refine ⟨?_, ?_⟩
      · rw [hprod, mul_sub, mul_one, GroupRingFp.sub_coeff, mul_delta_coeff, zero_sub,
          h0, hA_neg_v, sub_zero]
      · intro z hz hcoeff
        rw [hprod, mul_sub, mul_one, GroupRingFp.sub_coeff, mul_delta_coeff] at hcoeff
        have hor : A.coeff z ≠ 0 ∨ A.coeff (z - v) ≠ 0 := by
          by_contra hboth
          push Not at hboth
          rw [hboth.1, hboth.2, sub_self] at hcoeff
          exact hcoeff rfl
        rcases hor with hAz | hAzv
        · rcases hsupp z hz hAz with ⟨Iprev, hne_prev, hsum_prev⟩
          refine ⟨Iprev.map ⟨Fin.castSucc, Fin.castSucc_injective m⟩, hne_prev.map, ?_⟩
          simpa [subseqSum, Sprev] using hsum_prev
        · by_cases hzv : z - v = 0
          · have hzv_eq : z = v := sub_eq_zero.mp hzv
            refine ⟨{Fin.last m}, Finset.singleton_nonempty _, ?_⟩
            simp [v, hzv_eq]
          · rcases hsupp (z - v) hzv hAzv with ⟨Iprev, _, hsum_prev⟩
            let Ifull : Finset (Fin (m + 1)) :=
              insert (Fin.last m) (Iprev.map ⟨Fin.castSucc, Fin.castSucc_injective m⟩)
            have hnotmem :
                Fin.last m ∉ Iprev.map ⟨Fin.castSucc, Fin.castSucc_injective m⟩ := by
              simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
              intro i _ heq
              exact Fin.castSucc_ne_last i heq
            refine ⟨Ifull, Finset.insert_nonempty _ _, ?_⟩
            simp only [Ifull, subseqSum, Finset.sum_insert hnotmem, Finset.sum_map,
              Function.Embedding.coeFn_mk]
            change v + subseqSum Sprev Iprev = z
            rw [hsum_prev, add_sub_cancel]

/-- Standard basis element `e_j` of `HomocyclicGroup q r`. -/
def homocyclicBasis (q r : ℕ) [NeZero q] (j : Fin r) : HomocyclicGroup q r :=
  Pi.single j (1 : ZMod q)

/-- Augmentation generator `η_j = 1 - δ_{e_j}` in `GroupRingFp p (HomocyclicGroup (p ^ k) r)`. -/
def etaBasis (p k r : ℕ) [NeZero (p ^ k)] (j : Fin r) :
    GroupRingFp p (HomocyclicGroup (p ^ k) r) :=
  1 - GroupRingFp.delta p (homocyclicBasis (p ^ k) r j)

/-- Monomial `∏ j, η_j^{m j}` in the augmentation generators. -/
def etaMonomial (p k r : ℕ) [NeZero (p ^ k)] (m : Fin r → ℕ) :
    GroupRingFp p (HomocyclicGroup (p ^ k) r) :=
  ∏ j : Fin r, (etaBasis p k r j) ^ (m j)

theorem etaBasis_pow_prime_pow (p k r : ℕ) [Fact p.Prime] [NeZero (p ^ k)] (j : Fin r) :
    (etaBasis p k r j) ^ (p ^ k) = 0 := by
  unfold etaBasis
  rw [sub_pow_char_pow, one_pow, GroupRingFp.delta_pow]
  have hzero : (p ^ k) • homocyclicBasis (p ^ k) r j = 0 := by
    ext i
    rw [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  rw [hzero, GroupRingFp.delta_zero, sub_self]

theorem etaMonomial_mul (p k r : ℕ) [NeZero (p ^ k)] (m n : Fin r → ℕ) :
    etaMonomial p k r m * etaMonomial p k r n = etaMonomial p k r (fun j => m j + n j) := by
  unfold etaMonomial
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← pow_add]

theorem etaMonomial_eq_zero_of_sum_gt (p k r : ℕ) [Fact p.Prime] [NeZero (p ^ k)]
    (m : Fin r → ℕ) (hm : r * (p ^ k - 1) + 1 ≤ ∑ j : Fin r, m j) :
    etaMonomial p k r m = 0 := by
  have hex : ∃ j : Fin r, p ^ k ≤ m j := by
    by_contra hall
    push Not at hall
    have hp_pos : 1 ≤ p ^ k := Nat.one_le_pow k p (Fact.out : p.Prime).pos
    have hle : ∀ j ∈ (Finset.univ : Finset (Fin r)), m j ≤ p ^ k - 1 := by
      intro j _
      have hj := hall j
      omega
    have hsum_le : (∑ j : Fin r, m j) ≤ ∑ _j : Fin r, (p ^ k - 1) :=
      Finset.sum_le_sum hle
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_le
    omega
  rcases hex with ⟨j₀, hj₀⟩
  unfold etaMonomial
  refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
  have hsplit : m j₀ = p ^ k + (m j₀ - p ^ k) := by omega
  rw [hsplit, pow_add, etaBasis_pow_prime_pow, zero_mul]

/-- Inductive filtration of elements in `GroupRingFp p (HomocyclicGroup (p ^ k) r)` expressible as
`ℤ`-linear combinations of `ZMod p`-scaled `η`-monomials of total degree at least `d`. -/
inductive InHighDegree (p k r : ℕ) [NeZero (p ^ k)] :
    ℕ → GroupRingFp p (HomocyclicGroup (p ^ k) r) → Prop
  | gen {d : ℕ} (c : ZMod p) (m : Fin r → ℕ) (hm : d ≤ ∑ j : Fin r, m j) :
      InHighDegree p k r d (GroupRingFp.smulFp c (etaMonomial p k r m))
  | zero (d : ℕ) : InHighDegree p k r d 0
  | add {d : ℕ} {x y : GroupRingFp p (HomocyclicGroup (p ^ k) r)} :
      InHighDegree p k r d x → InHighDegree p k r d y → InHighDegree p k r d (x + y)
  | neg {d : ℕ} {x : GroupRingFp p (HomocyclicGroup (p ^ k) r)} :
      InHighDegree p k r d x → InHighDegree p k r d (-x)

theorem InHighDegree.mono {p k r : ℕ} [NeZero (p ^ k)] {a b : ℕ} (hab : a ≤ b)
    {x : GroupRingFp p (HomocyclicGroup (p ^ k) r)} (hx : InHighDegree p k r b x) :
    InHighDegree p k r a x := by
  induction hx with
  | gen c m hm => exact InHighDegree.gen c m (le_trans hab hm)
  | zero => exact InHighDegree.zero a
  | add _ _ ihx ihy => exact InHighDegree.add ihx ihy
  | neg _ ihx => exact InHighDegree.neg ihx

theorem InHighDegree.sub {p k r : ℕ} [NeZero (p ^ k)] {d : ℕ}
    {x y : GroupRingFp p (HomocyclicGroup (p ^ k) r)}
    (hx : InHighDegree p k r d x) (hy : InHighDegree p k r d y) :
    InHighDegree p k r d (x - y) := by
  rw [sub_eq_add_neg]
  exact InHighDegree.add hx (InHighDegree.neg hy)

theorem InHighDegree.mul {p k r : ℕ} [NeZero (p ^ k)] {a b : ℕ}
    {x y : GroupRingFp p (HomocyclicGroup (p ^ k) r)}
    (hx : InHighDegree p k r a x) (hy : InHighDegree p k r b y) :
    InHighDegree p k r (a + b) (x * y) := by
  induction hx generalizing b y with
  | gen c m hm =>
      induction hy with
      | gen c' m' hm' =>
          rw [GroupRingFp.smulFp_mul_smulFp, etaMonomial_mul]
          refine InHighDegree.gen (c * c') (fun j => m j + m' j) ?_
          rw [Finset.sum_add_distrib]
          exact Nat.add_le_add hm hm'
      | zero =>
          rw [mul_zero]
          exact InHighDegree.zero (a + b)
      | add _ _ ih1 ih2 =>
          rw [mul_add]
          exact InHighDegree.add ih1 ih2
      | neg _ ih1 =>
          rw [mul_neg]
          exact InHighDegree.neg ih1
  | zero =>
      rw [zero_mul]
      exact InHighDegree.zero (a + b)
  | add _ _ ihx1 ihx2 =>
      rw [add_mul]
      exact InHighDegree.add (ihx1 hy) (ihx2 hy)
  | neg _ ihx1 =>
      rw [neg_mul]
      exact InHighDegree.neg (ihx1 hy)

theorem InHighDegree.eq_zero_of_ge {p k r : ℕ} [Fact p.Prime] [NeZero (p ^ k)] {d : ℕ}
    {x : GroupRingFp p (HomocyclicGroup (p ^ k) r)}
    (hx : InHighDegree p k r d x) (hd : r * (p ^ k - 1) + 1 ≤ d) :
    x = 0 := by
  induction hx with
  | gen c m hm =>
      rw [etaMonomial_eq_zero_of_sum_gt p k r m (le_trans hd hm), GroupRingFp.smulFp_zero_right]
  | zero => rfl
  | add _ _ ihx ihy => rw [ihx, ihy, add_zero]
  | neg _ ihx => rw [ihx, neg_zero]

theorem inHighDegree_one_sub_delta_add {p k r : ℕ} [NeZero (p ^ k)]
    {g h : HomocyclicGroup (p ^ k) r}
    (hg : InHighDegree p k r 1 (1 - GroupRingFp.delta p g))
    (hh : InHighDegree p k r 1 (1 - GroupRingFp.delta p h)) :
    InHighDegree p k r 1 (1 - GroupRingFp.delta p (g + h)) := by
  have hid : (1 : GroupRingFp p (HomocyclicGroup (p ^ k) r)) - GroupRingFp.delta p (g + h) =
      ((1 - GroupRingFp.delta p g) + (1 - GroupRingFp.delta p h)) -
        (1 - GroupRingFp.delta p g) * (1 - GroupRingFp.delta p h) := by
    rw [← GroupRingFp.delta_mul]
    ring
  rw [hid]
  refine InHighDegree.sub (InHighDegree.add hg hh) ?_
  exact InHighDegree.mono (by omega : 1 ≤ 1 + 1) (InHighDegree.mul hg hh)

theorem inHighDegree_one_sub_delta_nsmul {p k r : ℕ} [NeZero (p ^ k)]
    {g : HomocyclicGroup (p ^ k) r}
    (hg : InHighDegree p k r 1 (1 - GroupRingFp.delta p g)) :
    ∀ m : ℕ, InHighDegree p k r 1 (1 - GroupRingFp.delta p (m • g))
  | 0 => by
      simpa using InHighDegree.zero 1
  | m + 1 => by
      rw [succ_nsmul]
      exact inHighDegree_one_sub_delta_add (inHighDegree_one_sub_delta_nsmul hg m) hg

theorem inHighDegree_one_sub_delta_basis (p k r : ℕ) [NeZero (p ^ k)] (j : Fin r) :
    InHighDegree p k r 1 (1 - GroupRingFp.delta p (homocyclicBasis (p ^ k) r j)) := by
  have hEq : (1 : GroupRingFp p (HomocyclicGroup (p ^ k) r)) -
      GroupRingFp.delta p (homocyclicBasis (p ^ k) r j) =
      GroupRingFp.smulFp 1 (etaMonomial p k r (Pi.single j 1)) := by
    rw [GroupRingFp.smulFp_one]
    unfold etaMonomial
    rw [Finset.prod_eq_single j]
    · simp [etaBasis]
    · intro i _ hij
      simp [Pi.single_eq_of_ne hij]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [hEq]
  refine InHighDegree.gen 1 (Pi.single j 1) ?_
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    exact Pi.single_eq_of_ne hij 1
  · intro hj
    exact absurd (Finset.mem_univ j) hj

theorem inHighDegree_one_sub_delta_all (p k r : ℕ) [NeZero (p ^ k)]
    (v : HomocyclicGroup (p ^ k) r) :
    InHighDegree p k r 1 (1 - GroupRingFp.delta p v) := by
  have hv : v = ∑ j : Fin r, (v j).val • homocyclicBasis (p ^ k) r j := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, homocyclicBasis]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne (Ne.symm hji)]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hv]
  refine Finset.sum_induction
    (fun j : Fin r => (v j).val • homocyclicBasis (p ^ k) r j)
    (fun w => InHighDegree p k r 1 (1 - GroupRingFp.delta p w))
    (fun _ _ ha hb => inHighDegree_one_sub_delta_add ha hb)
    (by simpa using InHighDegree.zero 1)
    (fun j _ => inHighDegree_one_sub_delta_nsmul (inHighDegree_one_sub_delta_basis p k r j) (v j).val)

theorem inHighDegree_prod_succ {p k r : ℕ} [NeZero (p ^ k)] :
    ∀ (m : ℕ) (f : Fin (m + 1) → GroupRingFp p (HomocyclicGroup (p ^ k) r)),
      (∀ i, InHighDegree p k r 1 (f i)) →
      InHighDegree p k r (m + 1) (∏ i : Fin (m + 1), f i)
  | 0, f, hf => by
      simpa using hf 0
  | m + 1, f, hf => by
      rw [Fin.prod_univ_castSucc]
      have ih := inHighDegree_prod_succ m (fun i => f (Fin.castSucc i)) (fun i => hf _)
      exact InHighDegree.mul ih (hf (Fin.last (m + 1)))

/-- **Olson's Prime-Power Upper Bound (1969)**: For every prime `p`, `k ≥ 1`, and `r ≥ 0`, every
sequence of length `r * (p ^ k - 1) + 1` over `HomocyclicGroup (p ^ k) r` admits a nonempty
zero-sum subsequence (`D(C_{p^k}^r) ≤ r * (p ^ k - 1) + 1`). -/
theorem everySeqHasNonemptyZeroSum_prime_pow {p k : ℕ} (hp : p.Prime) (_hk : 1 ≤ k) (r : ℕ) :
    EverySeqHasNonemptyZeroSum (HomocyclicGroup (p ^ k) r) (homocyclicClassicalBound (p ^ k) r) := by
  have : Fact p.Prime := ⟨hp⟩
  have hpk_pos : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
  have : NeZero (p ^ k) := ⟨by omega⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  intro S hS
  let m : ℕ := r * (p ^ k - 1)
  have hdeg : InHighDegree p k r (m + 1)
      (∏ i : Fin (m + 1), ((1 : GroupRingFp p (HomocyclicGroup (p ^ k) r)) -
        GroupRingFp.delta p (S i))) :=
    inHighDegree_prod_succ m
      (fun i => (1 : GroupRingFp p (HomocyclicGroup (p ^ k) r)) - GroupRingFp.delta p (S i))
      (fun i => inHighDegree_one_sub_delta_all p k r (S i))
  have hprod_zero :
      (∏ i : Fin (m + 1), ((1 : GroupRingFp p (HomocyclicGroup (p ^ k) r)) -
        GroupRingFp.delta p (S i))) = 0 :=
    InHighDegree.eq_zero_of_ge hdeg (le_refl (m + 1))
  have hcoeff_one :
      (∏ i : Fin (m + 1), ((1 : GroupRingFp p (HomocyclicGroup (p ^ k) r)) -
        GroupRingFp.delta p (S i))).coeff 0 = 1 :=
    (prod_one_sub_delta_zero_sumfree_invariant S hS).1
  rw [hprod_zero, GroupRingFp.zero_coeff] at hcoeff_one
  exact zero_ne_one hcoeff_one

/-- **Olson's Prime-Power Homocyclic Theorem**: The 1969 van Emde Boas–Kruyswijk conjecture holds
unconditionally at `(p ^ k, r)` for every prime `p`, `k ≥ 1`, and `r ≥ 0`. -/
theorem vanEmdeBoasKruyswijkAt_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (r : ℕ) :
    VanEmdeBoasKruyswijkAt (p ^ k) r := by
  have hpk_pos : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
  exact ⟨admitsZeroSumFree_homocyclic_classical hpk_pos r,
    everySeqHasNonemptyZeroSum_prime_pow hp hk r⟩

/-- The 1969 van Emde Boas–Kruyswijk conjecture holds unconditionally whenever `IsPrimePow n`. -/
theorem vanEmdeBoasKruyswijkAt_isPrimePow {n : ℕ} (hn : IsPrimePow n) (r : ℕ) :
    VanEmdeBoasKruyswijkAt n r := by
  rw [isPrimePow_nat_iff] at hn
  rcases hn with ⟨p, k, hp, hk, rfl⟩
  exact vanEmdeBoasKruyswijkAt_prime_pow hp hk r

/-- Every integer `n ≥ 2` that is not a prime power admits a nontrivial coprime factorization
`n = P * Q` with `1 < P`, `1 < Q`, and `Nat.Coprime P Q`. -/
theorem exists_coprime_factors_of_not_isPrimePow {n : ℕ} (hn : 2 ≤ n) (hnot : ¬ IsPrimePow n) :
    ∃ P Q : ℕ, 1 < P ∧ 1 < Q ∧ Nat.Coprime P Q ∧ P * Q = n := by
  have hn_ne_one : n ≠ 1 := by omega
  have hn_ne_zero : n ≠ 0 := by omega
  let p : ℕ := n.minFac
  have hp : p.Prime := Nat.minFac_prime hn_ne_one
  have hdvd : p ∣ n := Nat.minFac_dvd n
  let k : ℕ := n.factorization p
  let P : ℕ := p ^ k
  let Q : ℕ := n / P
  have hk_pos : 0 < k := hp.factorization_pos_of_dvd hn_ne_zero hdvd
  have hP_gt : 1 < P := Nat.one_lt_pow (by omega : k ≠ 0) hp.one_lt
  have hP_dvd : P ∣ n := Nat.ordProj_dvd n p
  have hPQ : P * Q = n := Nat.mul_div_cancel' hP_dvd
  have hcop : Nat.Coprime P Q := (Nat.coprime_ordCompl hp hn_ne_zero).pow_left k
  have hQ_gt : 1 < Q := by
    by_contra hle
    push Not at hle
    interval_cases Q
    · rw [mul_zero] at hPQ
      omega
    · rw [mul_one] at hPQ
      apply hnot
      rw [← hPQ, isPrimePow_nat_iff]
      exact ⟨p, k, hp, hk_pos, rfl⟩
  exact ⟨P, Q, hP_gt, hQ_gt, hcop, hPQ⟩

/-- **Prime-Power Group-Ring Barrier**: Any counterexample `(n, r)` (`1 ≤ n`, `1 ≤ r`) to the
van Emde Boas–Kruyswijk conjecture must have `2 ≤ r`, `¬ IsPrimePow n`, and a nontrivial coprime
factorization `n = P * Q` (`1 < P`, `1 < Q`, `Nat.Coprime P Q`). -/
theorem primePowerBarrier_of_counterexample {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hfail : ¬ VanEmdeBoasKruyswijkAt n r) :
    2 ≤ r ∧ ¬ IsPrimePow n ∧ ∃ P Q : ℕ, 1 < P ∧ 1 < Q ∧ Nat.Coprime P Q ∧ P * Q = n := by
  have hr_ge : 2 ≤ r := by
    by_contra hlt
    have hr1 : r = 1 := by omega
    subst hr1
    exact hfail (vanEmdeBoasKruyswijkAt_rank_one hn)
  have hn_ge : 2 ≤ n := by
    by_contra hlt
    have hn1 : n = 1 := by omega
    subst hn1
    apply hfail
    refine ⟨admitsZeroSumFree_homocyclic_classical (le_refl 1) r, ?_⟩
    have hcard : Fintype.card (HomocyclicGroup 1 r) = 1 := by simp [HomocyclicGroup]
    have hbound : homocyclicClassicalBound 1 r = Fintype.card (HomocyclicGroup 1 r) := by
      simp [homocyclicClassicalBound]
    rw [hbound]
    exact everySeqHasNonemptyZeroSum_card (HomocyclicGroup 1 r)
  have hnot_pp : ¬ IsPrimePow n := fun hpp => hfail (vanEmdeBoasKruyswijkAt_isPrimePow hpp r)
  exact ⟨hr_ge, hnot_pp, exists_coprime_factors_of_not_isPrimePow hn_ge hnot_pp⟩

end PrimePowerProof

end TruthMines.Results.DavenportConstantHomocyclicBounds
