module

public import TruthMines.Results.MixedAbelianGroupDeterminants.FrobeniusGroupRingLinearization

/-!
# Level-`s` Mixed-Quotient Reduction and Two-Level Cyclotomic Telescoping on `ℤ_{p^2} × ℤ_p`

This module develops the pure-kernel Fourier and cyclotomic group-ring machinery underlying our
level-2 mixed abelian `p`-group determinant bounds for `p = 3` (`ℤ_{3^t} × ℤ_3`, `t ≥ 3`) and
`p = 5` (`ℤ_{25} × ℤ_5`):

1. **General Level-`s` Mixed-Quotient Fourier Determinant Reduction (`1 ≤ s ≤ t`)**:
   Generalizing `MixedQuotientFourierReduction` (`s = 1`) to any intermediate cyclotomic level
   `1 ≤ s ≤ t`, for any profile `F : ZMod (p ^ s) × ZMod p → ℤ` we define
   `mixedLevelPullbackVec p t s F : ZMod (p ^ t) × ZMod p → ℤ` representing `(1 - X) + π_{t → s}^*(F)`
   and `mixedLevelCompanionVec p t s F : ZMod (p ^ s) × ZMod p → ℤ` representing
   `(1 - X) + p^{t - s} F`, proving exact sum preservation (`sum_mixedLevelPullbackVec`) and
   `groupDet (mixedLevelPullbackVec p t s F) = p^{(t - s) * p} * groupDet (mixedLevelCompanionVec p t s F)`
   (`groupDet_mixedLevelPullbackVec_eq`).
2. **Universal Two-Level Fourier Telescoping Formula on `ℤ_{p^2} × ℤ_p`**:
   Defines `twoLevelNumerator p U Q₁ Q₂ : ZMod (p ^ 2) × ZMod p → ℤ` coupling a vertical profile
   `U : ZMod p → ℤ`, `p` level-1 line profiles `Q₁ : ZMod p → CycGroupRing p` each having
   augmentation sum zero (`∀ b : ZMod p, ∑ z : ZMod p, (Q₁ b).fn z = 0`, i.e., coefficient sum zero
   in `ℤ[ℤ_p]` for each `b` individually), and `p` level-2 line profiles
   `Q₂ : ZMod p → CycGroupRing (p ^ 2)` via telescoping subtraction of their `ℤ_p`-projections
   `projLevel2RingHom p (Q₂ b)`, and proves `fourier_twoLevelNumerator` giving the exact 2D
   character evaluation across all four character strata of `ℤ_{p^2} × ℤ_p`.
3. **Functorial Group-Ring Homomorphisms on `CycGroupRing N`**:
   Constructs `CycGroupRing.evalRingHom` (`ℤ[ℤ_N] →+* R` at any `N`-th root of unity) and
   `CycGroupRing.mapAddMonoidHom` (`ℤ[ℤ_N] →+* ℤ[ℤ_M]` along any `φ : ZMod N →+ ZMod M`),
   specializing to the level-2 quotient projection `projLevel2RingHom p : ℤ[ℤ_{p^2}] →+* ℤ[ℤ_p]`
   and Galois endomorphisms `galoisConj N u : ℤ[ℤ_N] →+* ℤ[ℤ_N]`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.MixedAbelianGroupDeterminants

open scoped BigOperators
open Finset TruthMines.VandiverBernoulliGroupDeterminants

/-! ## Part 1: Functorial Ring Homomorphisms on `CycGroupRing N` -/

namespace CycGroupRing

/-- Evaluation ring homomorphism `ℤ[ℤ_N] →+* R` sending `[z]` to `ξ ^ z.val` for any `ξ : R`
satisfying `ξ ^ N = 1`. -/
def evalRingHom {N : ℕ} [NeZero N] {R : Type*} [CommRing R]
    (ξ : R) (hξ : ξ ^ N = 1) : CycGroupRing N →+* R where
  toFun a := ∑ z : ZMod N, (a.fn z : R) * ξ ^ z.val
  map_zero' := by simp
  map_one' := by
    rw [Finset.sum_eq_single (0 : ZMod N)]
    · simp [cycOne]
    · intro z _ hz; simp [cycOne, hz]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ 0))
  map_add' a b := by
    simp only [add_fn, Int.cast_add, add_mul, Finset.sum_add_distrib]
  map_mul' a b := by
    have hξ_mod : ∀ n : ℕ, ξ ^ (n % N) = ξ ^ n := fun n => by
      conv_rhs => rw [← Nat.div_add_mod n N, pow_add, pow_mul, hξ, one_pow, one_mul]
    simp only [mul_fn, cycMul, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum,
      ← Equiv.sum_comp (Equiv.addLeft x)
        (fun t : ZMod N => (a.fn x : R) * (b.fn (t - x) : R) * ξ ^ t.val)]
    refine Finset.sum_congr rfl fun y _ => ?_
    change (a.fn x : R) * (b.fn (x + y - x) : R) * ξ ^ (x + y).val =
      (a.fn x : R) * ξ ^ x.val * ((b.fn y : R) * ξ ^ y.val)
    rw [add_sub_cancel_left, ZMod.val_add, hξ_mod, pow_add]
    ring

/-- Functorial pushforward ring homomorphism `ℤ[ℤ_N] →+* ℤ[ℤ_M]` induced by an additive
homomorphism `φ : ZMod N →+ ZMod M`. -/
def mapAddMonoidHom {N M : ℕ} [NeZero N] [NeZero M]
    (φ : ZMod N →+ ZMod M) : CycGroupRing N →+* CycGroupRing M where
  toFun a := ⟨fun w => ∑ z : ZMod N, if φ z = w then a.fn z else 0⟩
  map_zero' := by ext w; simp
  map_one' := by
    ext w
    dsimp only [one_fn, cycOne]
    rw [Finset.sum_eq_single (0 : ZMod N)]
    · simp [map_zero, eq_comm]
    · intro z _ hz; simp [hz]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ 0))
  map_add' a b := by
    ext w
    dsimp only [add_fn]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> ring
  map_mul' a b := by
    ext w
    dsimp only [mul_fn]
    unfold cycMul
    have hfib : ∀ (z : ZMod N),
        (if φ z = w then ∑ x : ZMod N, a.fn x * b.fn (z - x) else 0) =
          ∑ x : ZMod N, if φ z = w then a.fn x * b.fn (z - x) else 0 := fun z => by
      split_ifs
      · rfl
      · simp
    simp_rw [hfib]
    rw [Finset.sum_comm]
    have hinner : ∀ x : ZMod N,
        (∑ z : ZMod N, if φ z = w then a.fn x * b.fn (z - x) else 0) =
          ∑ y : ZMod N, if φ x + φ y = w then a.fn x * b.fn y else 0 := fun x => by
      rw [← Equiv.sum_comp (Equiv.addLeft x)
        (fun z => if φ z = w then a.fn x * b.fn (z - x) else 0)]
      refine Finset.sum_congr rfl fun y _ => ?_
      change (if φ (x + y) = w then a.fn x * b.fn (x + y - x) else 0) =
        if φ x + φ y = w then a.fn x * b.fn y else 0
      rw [add_sub_cancel_left, map_add]
    simp_rw [hinner]
    have hrhs :
        (∑ u : ZMod M, (∑ x : ZMod N, if φ x = u then a.fn x else 0) *
          (∑ y : ZMod N, if φ y = w - u then b.fn y else 0)) =
          ∑ x : ZMod N, ∑ y : ZMod N,
            if φ x + φ y = w then a.fn x * b.fn y else 0 := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single (φ x)]
      · simp only [↓reduceIte]
        have heq : (φ y = w - φ x) ↔ (φ x + φ y = w) := by
          constructor
          · intro h; rw [h, add_sub_cancel]
          · intro h; rw [← h, add_sub_cancel_left]
        simp only [heq]
        split_ifs <;> ring
      · intro u _ hux
        have hux' : ¬ (φ x = u) := hux.symm
        simp only [hux', ↓reduceIte, zero_mul]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ (φ x)))
    rw [hrhs]

theorem evalRingHom_mapAddMonoidHom {N M : ℕ} [NeZero N] [NeZero M] {R : Type*} [CommRing R]
    (φ : ZMod N →+ ZMod M) (ξ : R) (hξ : ξ ^ M = 1) (η : R) (hη : η ^ N = 1)
    (hcompat : ∀ z : ZMod N, ξ ^ (φ z).val = η ^ z.val) (a : CycGroupRing N) :
    evalRingHom ξ hξ (mapAddMonoidHom φ a) = evalRingHom η hη a := by
  dsimp only [evalRingHom, mapAddMonoidHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  simp_rw [Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single (φ z)]
  · simp [hcompat z]
  · intro w _ hw; simp [hw.symm]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ (φ z)))

/-- Galois endomorphism `σ_u : ℤ[ℤ_N] →+* ℤ[ℤ_N]` induced by `z ↦ u * z`. -/
def galoisConj (N : ℕ) [NeZero N] (u : ZMod N) : CycGroupRing N →+* CycGroupRing N :=
  mapAddMonoidHom (AddMonoidHom.mulLeft u)

theorem evalRingHom_galoisConj {N : ℕ} [NeZero N] {R : Type*} [CommRing R]
    (ξ : R) (hξ : ξ ^ N = 1) (u : ZMod N) (a : CycGroupRing N) :
    evalRingHom ξ hξ (galoisConj N u a) =
      evalRingHom (ξ ^ u.val) (by rw [← pow_mul, mul_comm, pow_mul, hξ, one_pow]) a := by
  have hξ_mod : ∀ n : ℕ, ξ ^ (n % N) = ξ ^ n := fun n => by
    conv_rhs => rw [← Nat.div_add_mod n N, pow_add, pow_mul, hξ, one_pow, one_mul]
  refine evalRingHom_mapAddMonoidHom (AddMonoidHom.mulLeft u) ξ hξ (ξ ^ u.val) _ ?_ a
  intro z
  change ξ ^ (u * z).val = (ξ ^ u.val) ^ z.val
  rw [ZMod.val_mul, hξ_mod, pow_mul]

end CycGroupRing

/-! ## Part 2: General Level-`s` Mixed-Quotient Fourier Determinant Reduction (`1 ≤ s ≤ t`) -/

/-- Level-`s` mixed pullback perturbation `(1 - X) + π_{t → s}^*(F)` on `ZMod (p ^ t) × ZMod p`
associated to a profile `F : ZMod (p ^ s) × ZMod p → ℤ`. -/
def mixedLevelPullbackVec (p t s : ℕ) [NeZero p] (F : ZMod (p ^ s) × ZMod p → ℤ) :
    ZMod (p ^ t) × ZMod p → ℤ :=
  fun u =>
    (if u.1 = 0 ∧ u.2 = 0 then 1 else 0) -
      (if u.1 = 1 ∧ u.2 = 0 then 1 else 0) +
      F ((u.1.val : ZMod (p ^ s)), u.2)

/-- Level-`s` companion vector `(1 - X) + p^{t - s} F` on `ZMod (p ^ s) × ZMod p` capturing the
`p^{s + 1}` characters of `ZMod (p ^ t) × ZMod p` whose first coordinate has order dividing `p^s`. -/
def mixedLevelCompanionVec (p t s : ℕ) [NeZero p] (F : ZMod (p ^ s) × ZMod p → ℤ) :
    ZMod (p ^ s) × ZMod p → ℤ :=
  fun u =>
    (if u.1 = 0 ∧ u.2 = 0 then 1 else 0) -
      (if u.1 = 1 ∧ u.2 = 0 then 1 else 0) +
      (p : ℤ) ^ (t - s) * F u

private def zmodLevelFiberEquiv (p : ℕ) [NeZero p] {t s : ℕ} (hst : s ≤ t) :
    ZMod (p ^ (t - s)) × ZMod (p ^ s) ≃ ZMod (p ^ t) where
  toFun ua := ((p ^ s * ua.1.val + ua.2.val : ℕ) : ZMod (p ^ t))
  invFun x := (((x.val / p ^ s : ℕ) : ZMod (p ^ (t - s))), ((x.val % p ^ s : ℕ) : ZMod (p ^ s)))
  left_inv := by
    rintro ⟨u, a⟩
    have hps_pos : 0 < p ^ s := pow_pos (Nat.pos_of_ne_zero (NeZero.ne p)) s
    have hu_lt : u.val < p ^ (t - s) := ZMod.val_lt u
    have ha_lt : a.val < p ^ s := ZMod.val_lt a
    have hsum_lt : p ^ s * u.val + a.val < p ^ t := by
      have hle : u.val + 1 ≤ p ^ (t - s) := Nat.succ_le_of_lt hu_lt
      calc
        p ^ s * u.val + a.val < p ^ s * u.val + p ^ s := Nat.add_lt_add_left ha_lt _
        _ = p ^ s * (u.val + 1) := by ring
        _ ≤ p ^ s * p ^ (t - s) := Nat.mul_le_mul_left (p ^ s) hle
        _ = p ^ t := by rw [← pow_add, Nat.add_sub_of_le hst]
    have hval := ZMod.val_natCast_of_lt hsum_lt
    have hdiv : (p ^ s * u.val + a.val) / p ^ s = u.val := by
      rw [Nat.mul_add_div hps_pos, Nat.div_eq_of_lt ha_lt, add_zero]
    have hmod : (p ^ s * u.val + a.val) % p ^ s = a.val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha_lt]
    ext <;> dsimp only
    · rw [hval, hdiv, ZMod.natCast_zmod_val]
    · rw [hval, hmod, ZMod.natCast_zmod_val]
  right_inv x := by
    have hps_pos : 0 < p ^ s := pow_pos (Nat.pos_of_ne_zero (NeZero.ne p)) s
    have hx_lt : x.val < p ^ t := ZMod.val_lt x
    have hq_lt : x.val / p ^ s < p ^ (t - s) := by
      rw [Nat.div_lt_iff_lt_mul hps_pos, mul_comm, ← pow_add, Nat.add_sub_of_le hst]
      exact hx_lt
    have hr_lt : x.val % p ^ s < p ^ s := Nat.mod_lt x.val hps_pos
    dsimp only
    rw [ZMod.val_natCast_of_lt hq_lt, ZMod.val_natCast_of_lt hr_lt,
      Nat.div_add_mod, ZMod.natCast_zmod_val]

private theorem zmodLevelFiberEquiv_val (p : ℕ) [NeZero p] {t s : ℕ} (hst : s ≤ t)
    (u : ZMod (p ^ (t - s))) (a : ZMod (p ^ s)) :
    (zmodLevelFiberEquiv p hst (u, a)).val = p ^ s * u.val + a.val := by
  have hu_lt : u.val < p ^ (t - s) := ZMod.val_lt u
  have ha_lt : a.val < p ^ s := ZMod.val_lt a
  have hsum_lt : p ^ s * u.val + a.val < p ^ t := by
    have hle : u.val + 1 ≤ p ^ (t - s) := Nat.succ_le_of_lt hu_lt
    calc
      p ^ s * u.val + a.val < p ^ s * u.val + p ^ s := Nat.add_lt_add_left ha_lt _
      _ = p ^ s * (u.val + 1) := by ring
      _ ≤ p ^ s * p ^ (t - s) := Nat.mul_le_mul_left (p ^ s) hle
      _ = p ^ t := by rw [← pow_add, Nat.add_sub_of_le hst]
  exact ZMod.val_natCast_of_lt hsum_lt

/-- Exact total sum of `mixedLevelPullbackVec p t s F`. -/
theorem sum_mixedLevelPullbackVec {p t s : ℕ} [NeZero p] (hp : 2 ≤ p)
    (hs : 1 ≤ s) (hst : s ≤ t) (F : ZMod (p ^ s) × ZMod p → ℤ) :
    ∑ u : ZMod (p ^ t) × ZMod p, mixedLevelPullbackVec p t s F u =
      (p : ℤ) ^ (t - s) * ∑ w : ZMod (p ^ s) × ZMod p, F w := by
  unfold mixedLevelPullbackVec
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hd0 : (∑ u : ZMod (p ^ t) × ZMod p,
      if u.1 = 0 ∧ u.2 = 0 then (1 : ℤ) else 0) = 1 := by
    rw [Finset.sum_eq_single ((0, 0) : ZMod (p ^ t) × ZMod p)]
    · simp
    · rintro ⟨x, y⟩ _ hne
      have hnot : ¬ (x = 0 ∧ y = 0) := fun ⟨hx, hy⟩ => hne (Prod.ext hx hy)
      simp [hnot]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hd1 : (∑ u : ZMod (p ^ t) × ZMod p,
      if u.1 = 1 ∧ u.2 = 0 then (1 : ℤ) else 0) = 1 := by
    rw [Finset.sum_eq_single ((1, 0) : ZMod (p ^ t) × ZMod p)]
    · simp
    · rintro ⟨x, y⟩ _ hne
      have hnot : ¬ (x = 1 ∧ y = 0) := fun ⟨hx, hy⟩ => hne (Prod.ext hx hy)
      simp [hnot]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have _ := hp
  have _ := hs
  rw [hd0, hd1, sub_self, zero_add, Fintype.sum_prod_type,
    ← Equiv.sum_comp (zmodLevelFiberEquiv p hst)
      (fun x : ZMod (p ^ t) => ∑ y : ZMod p, F ((x.val : ZMod (p ^ s)), y)),
    Fintype.sum_prod_type]
  have hmod : ∀ (u : ZMod (p ^ (t - s))) (a : ZMod (p ^ s)),
      (((zmodLevelFiberEquiv p hst (u, a)).val : ℕ) : ZMod (p ^ s)) = a := by
    intro u a
    rw [zmodLevelFiberEquiv_val p hst u a, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
      zero_mul, zero_add, ZMod.natCast_zmod_val]
  simp_rw [hmod]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_pow,
    Fintype.sum_prod_type]

/-- **General Level-`s` Mixed-Quotient Group Determinant Reduction Theorem**:
For every prime `p`, every `1 ≤ s ≤ t`, and every `F : ZMod (p ^ s) × ZMod p → ℤ`,
`groupDet (mixedLevelPullbackVec p t s F) = p^{(t - s) * p} * groupDet (mixedLevelCompanionVec p t s F)`. -/
theorem groupDet_mixedLevelPullbackVec_eq {p : ℕ} [NeZero p] (hp : p.Prime)
    {t s : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) (F : ZMod (p ^ s) × ZMod p → ℤ) :
    groupDet (mixedLevelPullbackVec p t s F) =
      (p : ℤ) ^ ((t - s) * p) * groupDet (mixedLevelCompanionVec p t s F) := by
  classical
  have ht : 1 ≤ t := le_trans hs hst
  have hpt_pos : 0 < p ^ t := pow_pos hp.pos t
  have hps_pos : 0 < p ^ s := pow_pos hp.pos s
  have hpts_pos : 0 < p ^ (t - s) := pow_pos hp.pos (t - s)
  obtain ⟨ω, hω⟩ := exists_charZero_primitiveRoot_pos (p ^ t) hpt_pos
  let K := (Polynomial.cyclotomic (p ^ t) ℚ).SplittingField
  let η : K := ω ^ (p ^ (t - s))
  let ζ : K := ω ^ (p ^ (t - 1))
  have hpt_split_s : p ^ t = p ^ (t - s) * p ^ s := by
    rw [← pow_add, Nat.sub_add_cancel hst]
  have hpt_split_1 : p ^ t = p ^ (t - 1) * p := by
    rw [← pow_succ, Nat.sub_add_cancel ht]
  have hη : IsPrimitiveRoot η (p ^ s) := hω.pow hpt_pos hpt_split_s
  have hζ : IsPrimitiveRoot ζ p := hω.pow hpt_pos hpt_split_1
  have hω_mod : ∀ n : ℕ, ω ^ (n % p ^ t) = ω ^ n := fun n => by
    conv_rhs => rw [← Nat.div_add_mod n (p ^ t), pow_add, pow_mul, hω.pow_eq_one,
      one_pow, one_mul]
  have hη_mod : ∀ n : ℕ, η ^ (n % p ^ s) = η ^ n := fun n => by
    conv_rhs => rw [← Nat.div_add_mod n (p ^ s), pow_add, pow_mul, hη.pow_eq_one,
      one_pow, one_mul]
  let emb : ZMod (p ^ s) → ZMod (p ^ t) := fun c => ((p ^ (t - s) * c.val : ℕ) : ZMod (p ^ t))
  have hemb_val : ∀ c : ZMod (p ^ s), (emb c).val = p ^ (t - s) * c.val := fun c => by
    have hlt : p ^ (t - s) * c.val < p ^ t := by
      rw [hpt_split_s]
      exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt c) hpts_pos
    exact ZMod.val_natCast_of_lt hlt
  have hemb_inj : Function.Injective emb := fun c₁ c₂ h => by
    have hv := congrArg ZMod.val h
    rw [hemb_val, hemb_val] at hv
    exact ZMod.val_injective (p ^ s) (Nat.eq_of_mul_eq_mul_left hpts_pos hv)
  let S_low : Finset (ZMod (p ^ t)) := Finset.univ.image emb
  have hmem_low : ∀ α : ZMod (p ^ t), α ∈ S_low ↔ p ^ (t - s) ∣ α.val := fun α => by
    simp only [S_low, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨c, rfl⟩; exact ⟨c.val, hemb_val c⟩
    · rintro ⟨q, hq⟩
      have hq_lt : q < p ^ s := by
        have hlt : p ^ (t - s) * q < p ^ (t - s) * p ^ s := by
          rw [← hq, ← hpt_split_s]; exact ZMod.val_lt α
        exact (Nat.mul_lt_mul_left hpts_pos).mp hlt
      refine ⟨(q : ZMod (p ^ s)), ?_⟩
      dsimp only [emb]
      rw [ZMod.val_natCast_of_lt hq_lt, ← hq, ZMod.natCast_zmod_val]
  let χ_pull : ZMod (p ^ t) × ZMod p → K := fun χ =>
    ∑ g : ZMod (p ^ t) × ZMod p,
      (mixedLevelPullbackVec p t s F g : K) * ω ^ (χ.1 * g.1).val * ζ ^ (χ.2 * g.2).val
  let χ_comp : ZMod (p ^ s) × ZMod p → K := fun χ =>
    ∑ g : ZMod (p ^ s) × ZMod p,
      (mixedLevelCompanionVec p t s F g : K) * η ^ (χ.1 * g.1).val * ζ ^ (χ.2 * g.2).val
  have hχ_eval : ∀ (α : ZMod (p ^ t)) (β : ZMod p),
      χ_pull (α, β) =
        (1 - ω ^ α.val) +
          (∑ u : ZMod (p ^ (t - s)), (ω ^ (p ^ s * α.val)) ^ u.val) *
            (∑ a : ZMod (p ^ s), ∑ y : ZMod p,
              (F (a, y) : K) * ω ^ (α.val * a.val) * ζ ^ (β * y).val) := by
    intro α β
    dsimp only [χ_pull, mixedLevelPullbackVec]
    simp_rw [Int.cast_add, Int.cast_sub, add_mul, sub_mul]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hd0 : (∑ g : ZMod (p ^ t) × ZMod p,
        ((if g.1 = 0 ∧ g.2 = 0 then (1 : ℤ) else 0 : ℤ) : K) *
          ω ^ (α * g.1).val * ζ ^ (β * g.2).val) = 1 := by
      rw [Finset.sum_eq_single ((0, 0) : ZMod (p ^ t) × ZMod p)]
      · simp
      · rintro ⟨x, y⟩ _ hne
        have hnot : ¬ (x = 0 ∧ y = 0) := fun ⟨hx, hy⟩ => hne (Prod.ext hx hy)
        simp [hnot]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    have hd1 : (∑ g : ZMod (p ^ t) × ZMod p,
        ((if g.1 = 1 ∧ g.2 = 0 then (1 : ℤ) else 0 : ℤ) : K) *
          ω ^ (α * g.1).val * ζ ^ (β * g.2).val) = ω ^ α.val := by
      rw [Finset.sum_eq_single ((1, 0) : ZMod (p ^ t) × ZMod p)]
      · simp
      · rintro ⟨x, y⟩ _ hne
        have hnot : ¬ (x = 1 ∧ y = 0) := fun ⟨hx, hy⟩ => hne (Prod.ext hx hy)
        simp [hnot]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    rw [hd0, hd1]
    congr 1
    rw [Fintype.sum_prod_type,
      ← Equiv.sum_comp (zmodLevelFiberEquiv p hst)
        (fun x : ZMod (p ^ t) =>
          ∑ y : ZMod p, (F ((x.val : ZMod (p ^ s)), y) : K) *
            ω ^ (α * x).val * ζ ^ (β * y).val),
      Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hmod_a : (((zmodLevelFiberEquiv p hst (u, a)).val : ℕ) : ZMod (p ^ s)) = a := by
      rw [zmodLevelFiberEquiv_val p hst u a, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
        zero_mul, zero_add, ZMod.natCast_zmod_val]
    have hexp_ω : ω ^ (α * zmodLevelFiberEquiv p hst (u, a)).val =
        (ω ^ (p ^ s * α.val)) ^ u.val * ω ^ (α.val * a.val) := by
      rw [ZMod.val_mul, hω_mod, zmodLevelFiberEquiv_val p hst u a,
        show α.val * (p ^ s * u.val + a.val) = (p ^ s * α.val) * u.val + α.val * a.val by ring,
        pow_add, pow_mul]
    rw [hmod_a, hexp_ω]
    ring
  have hχ_low : ∀ (c : ZMod (p ^ s)) (β : ZMod p), χ_pull (emb c, β) = χ_comp (c, β) := by
    intro c β
    rw [hχ_eval (emb c) β]
    have hω_emb1 : ω ^ (emb c).val = η ^ c.val := by
      rw [hemb_val c, pow_mul]
    have hω_ps : ω ^ (p ^ s * (emb c).val) = 1 := by
      rw [hemb_val c,
        show p ^ s * (p ^ (t - s) * c.val) = p ^ t * c.val by
          rw [hpt_split_s]; ring,
        pow_mul, hω.pow_eq_one, one_pow]
    have hsum_u : (∑ u : ZMod (p ^ (t - s)), (ω ^ (p ^ s * (emb c).val)) ^ u.val) =
        ((p : K) ^ (t - s)) := by
      simp [hω_ps, ZMod.card]
    have hω_ca : ∀ a : ZMod (p ^ s), ω ^ ((emb c).val * a.val) = η ^ (c * a).val := fun a => by
      rw [hemb_val c, show p ^ (t - s) * c.val * a.val = p ^ (t - s) * (c.val * a.val) by ring,
        pow_mul, ← hη_mod (c.val * a.val), ← ZMod.val_mul]
    rw [hω_emb1, hsum_u]
    dsimp only [χ_comp, mixedLevelCompanionVec]
    simp_rw [Int.cast_add, Int.cast_sub, add_mul, sub_mul]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hc0 : (∑ g : ZMod (p ^ s) × ZMod p,
        ((if g.1 = 0 ∧ g.2 = 0 then (1 : ℤ) else 0 : ℤ) : K) *
          η ^ (c * g.1).val * ζ ^ (β * g.2).val) = 1 := by
      rw [Finset.sum_eq_single ((0, 0) : ZMod (p ^ s) × ZMod p)]
      · simp
      · rintro ⟨x, y⟩ _ hne
        have hnot : ¬ (x = 0 ∧ y = 0) := fun ⟨hx, hy⟩ => hne (Prod.ext hx hy)
        simp [hnot]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    have hc1 : (∑ g : ZMod (p ^ s) × ZMod p,
        ((if g.1 = 1 ∧ g.2 = 0 then (1 : ℤ) else 0 : ℤ) : K) *
          η ^ (c * g.1).val * ζ ^ (β * g.2).val) = η ^ c.val := by
      rw [Finset.sum_eq_single ((1, 0) : ZMod (p ^ s) × ZMod p)]
      · simp
      · rintro ⟨x, y⟩ _ hne
        have hnot : ¬ (x = 1 ∧ y = 0) := fun ⟨hx, hy⟩ => hne (Prod.ext hx hy)
        simp [hnot]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    rw [hc0, hc1]
    congr 1
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hω_ca a, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    ac_rfl
  have hχ_high : ∀ α ∈ (Finset.univ : Finset (ZMod (p ^ t))) \ S_low, ∀ β : ZMod p,
      χ_pull (α, β) = 1 - ω ^ α.val := by
    intro α hα β
    have hnot_dvd : ¬ (p ^ (t - s) ∣ α.val) := by
      rw [← hmem_low α]
      exact (Finset.mem_sdiff.mp hα).2
    rw [hχ_eval α β]
    let ξ : K := ω ^ (p ^ s * α.val)
    have hξ_ne : ξ - 1 ≠ 0 := by
      intro h0
      have h1 : ω ^ (p ^ s * α.val) = 1 := sub_eq_zero.mp h0
      have hdvd : p ^ t ∣ p ^ s * α.val := (hω.pow_eq_one_iff_dvd _).mp h1
      have hdvd' : p ^ s * p ^ (t - s) ∣ p ^ s * α.val := by
        rwa [mul_comm, ← hpt_split_s]
      exact hnot_dvd ((Nat.mul_dvd_mul_iff_left hps_pos).mp hdvd')
    have hξ_pow : ξ ^ (p ^ (t - s)) = 1 := by
      have hmul_exp : ∀ n : ℕ, p ^ s * n * p ^ (t - s) = p ^ t * n := fun n => by
        calc
          p ^ s * n * p ^ (t - s) = (p ^ (t - s) * p ^ s) * n := by ring
          _ = p ^ t * n := by rw [← hpt_split_s]
      dsimp only [ξ]
      rw [← pow_mul, hmul_exp α.val, pow_mul, hω.pow_eq_one, one_pow]
    have hsum_zero : (∑ u : ZMod (p ^ (t - s)), ξ ^ u.val) = 0 := by
      have hbij : (∑ u : ZMod (p ^ (t - s)), ξ ^ u.val) =
          ∑ j ∈ Finset.range (p ^ (t - s)), ξ ^ j := by
        refine Finset.sum_bij (fun (u : ZMod (p ^ (t - s))) _ => u.val) ?_ ?_ ?_ ?_
        · intro u _; exact Finset.mem_range.mpr (ZMod.val_lt u)
        · intro u₁ _ u₂ _ h; exact ZMod.val_injective _ h
        · intro j hj
          exact ⟨(j : ZMod (p ^ (t - s))), Finset.mem_univ _,
            ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)⟩
        · intro _ _; rfl
      rw [hbij]
      apply mul_right_cancel₀ hξ_ne
      rw [geom_sum_mul, hξ_pow, sub_self, zero_mul]
    rw [hsum_zero, zero_mul, add_zero]
  have hprod_high_1d :
      (∏ α ∈ (Finset.univ : Finset (ZMod (p ^ t))) \ S_low, (1 - ω ^ α.val)) =
        (p : K) ^ (t - s) := by
    have hps_ne : ((p ^ s : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr hps_pos.ne'
    apply mul_left_cancel₀ hps_ne
    have hprod_η : (∏ c ∈ Finset.univ.erase (0 : ZMod (p ^ s)), (1 - η ^ c.val)) =
        ((p ^ s : ℕ) : K) := by
      rw [← prod_one_sub_pow_isPrimitiveRoot hps_pos hη]
      refine Finset.prod_bij (fun (c : ZMod (p ^ s)) _ => c.val) ?_ ?_ ?_ ?_
      · intro c hc
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_range.mpr (ZMod.val_lt c)⟩
        intro hv0; exact (Finset.mem_erase.mp hc).1 ((ZMod.val_eq_zero c).mp hv0)
      · intro c₁ _ c₂ _ h; exact ZMod.val_injective _ h
      · intro j hj
        have hj0 := (Finset.mem_erase.mp hj).1
        have hjlt := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
        refine ⟨(j : ZMod (p ^ s)), Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩,
          ZMod.val_natCast_of_lt hjlt⟩
        intro hz
        have hv := congrArg ZMod.val hz
        rw [ZMod.val_natCast_of_lt hjlt, ZMod.val_zero] at hv
        exact hj0 hv
      · intro _ _; rfl
    have hprod_ω : (∏ α ∈ Finset.univ.erase (0 : ZMod (p ^ t)), (1 - ω ^ α.val)) =
        ((p ^ t : ℕ) : K) := by
      rw [← prod_one_sub_pow_isPrimitiveRoot hpt_pos hω]
      refine Finset.prod_bij (fun (α : ZMod (p ^ t)) _ => α.val) ?_ ?_ ?_ ?_
      · intro α hα
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_range.mpr (ZMod.val_lt α)⟩
        intro hv0; exact (Finset.mem_erase.mp hα).1 ((ZMod.val_eq_zero α).mp hv0)
      · intro α₁ _ α₂ _ h; exact ZMod.val_injective _ h
      · intro j hj
        have hj0 := (Finset.mem_erase.mp hj).1
        have hjlt := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
        refine ⟨(j : ZMod (p ^ t)), Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩,
          ZMod.val_natCast_of_lt hjlt⟩
        intro hz
        have hv := congrArg ZMod.val hz
        rw [ZMod.val_natCast_of_lt hjlt, ZMod.val_zero] at hv
        exact hj0 hv
      · intro _ _; rfl
    have hlow_erase :
        (∏ α ∈ S_low.erase 0, (1 - ω ^ α.val)) = ((p ^ s : ℕ) : K) := by
      rw [← hprod_η]
      symm
      refine Finset.prod_bij (fun (c : ZMod (p ^ s)) _ => emb c) ?_ ?_ ?_ ?_
      · intro c hc
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_image_of_mem emb (Finset.mem_univ c)⟩
        intro he0
        have hc0 : emb 0 = 0 := by simp [emb]
        exact (Finset.mem_erase.mp hc).1 (hemb_inj (he0.trans hc0.symm))
      · intro c₁ _ c₂ _ h; exact hemb_inj h
      · intro α hα
        have hα0 := (Finset.mem_erase.mp hα).1
        rcases Finset.mem_image.mp (Finset.mem_erase.mp hα).2 with ⟨c, _, rfl⟩
        refine ⟨c, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ c⟩, rfl⟩
        intro hc0; subst hc0; exact hα0 (by simp [emb])
      · intro c _; rw [hemb_val c, pow_mul]
    have h0_in_low : (0 : ZMod (p ^ t)) ∈ S_low := by rw [hmem_low]; simp
    have hdisj : Disjoint (S_low.erase 0) ((Finset.univ : Finset (ZMod (p ^ t))) \ S_low) := by
      rw [Finset.disjoint_left]
      intro α h1 h2
      exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_of_mem_erase h1)
    have hunion : (S_low.erase 0) ∪ ((Finset.univ : Finset (ZMod (p ^ t))) \ S_low) =
        Finset.univ.erase (0 : ZMod (p ^ t)) := by
      ext α
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and]
      by_cases hα : α ∈ S_low
      · simp [hα]
      · have hne0 : α ≠ 0 := fun h0 => hα (h0 ▸ h0_in_low)
        simp [hα, hne0]
    have hcast_pt : ((p ^ t : ℕ) : K) = ((p ^ s : ℕ) : K) * (p : K) ^ (t - s) := by
      have h1 : p ^ t = p ^ s * p ^ (t - s) := by rw [hpt_split_s, mul_comm]
      exact (congrArg (Nat.cast : ℕ → K) h1).trans
        (by rw [Nat.cast_mul, Nat.cast_pow p (t - s)])
    calc
      ((p ^ s : ℕ) : K) * ∏ α ∈ (Finset.univ : Finset (ZMod (p ^ t))) \ S_low, (1 - ω ^ α.val)
        = (∏ α ∈ S_low.erase 0, (1 - ω ^ α.val)) *
            ∏ α ∈ (Finset.univ : Finset (ZMod (p ^ t))) \ S_low, (1 - ω ^ α.val) := by
            rw [hlow_erase]
      _ = ∏ α ∈ Finset.univ.erase (0 : ZMod (p ^ t)), (1 - ω ^ α.val) := by
            rw [← Finset.prod_union hdisj, hunion]
      _ = ((p ^ t : ℕ) : K) := hprod_ω
      _ = ((p ^ s : ℕ) : K) * (p : K) ^ (t - s) := hcast_pt
  have hcast_eq :
      ((groupDet (mixedLevelPullbackVec p t s F) : ℤ) : K) =
        (((p : ℤ) ^ ((t - s) * p) * groupDet (mixedLevelCompanionVec p t s F) : ℤ) : K) := by
    rw [groupDet_prod_zmod_eq_prod_fourier hω hζ (mixedLevelPullbackVec p t s F)]
    change (∏ χ : ZMod (p ^ t) × ZMod p, χ_pull χ) = _
    rw [Fintype.prod_prod_type]
    have huniv_split : (Finset.univ : Finset (ZMod (p ^ t))) =
        S_low ∪ ((Finset.univ : Finset (ZMod (p ^ t))) \ S_low) := by ext α; simp
    conv_lhs => rw [huniv_split, Finset.prod_union Finset.disjoint_sdiff]
    have hpart_low :
        (∏ α ∈ S_low, ∏ β : ZMod p, χ_pull (α, β)) =
          ((groupDet (mixedLevelCompanionVec p t s F) : ℤ) : K) := by
      dsimp only [S_low]
      rw [Finset.prod_image (fun c₁ _ c₂ _ h => hemb_inj h)]
      simp_rw [hχ_low]
      rw [← Fintype.prod_prod_type]
      exact (groupDet_prod_zmod_eq_prod_fourier hη hζ (mixedLevelCompanionVec p t s F)).symm
    have hpart_high :
        (∏ α ∈ (Finset.univ : Finset (ZMod (p ^ t))) \ S_low, ∏ β : ZMod p, χ_pull (α, β)) =
          (p : K) ^ ((t - s) * p) := by
      have hinner : ∀ α ∈ (Finset.univ : Finset (ZMod (p ^ t))) \ S_low,
          (∏ β : ZMod p, χ_pull (α, β)) = (1 - ω ^ α.val) ^ p := fun α hα => by
        rw [Finset.prod_congr rfl (fun β _ => hχ_high α hα β), Finset.prod_const,
          Finset.card_univ, ZMod.card]
      rw [Finset.prod_congr rfl hinner, Finset.prod_pow, hprod_high_1d, ← pow_mul]
    rw [hpart_low, hpart_high, Int.cast_mul, Int.cast_pow, Int.cast_natCast, mul_comm]
  exact Int.cast_injective hcast_eq

/-! ## Part 3: Universal Two-Level Fourier Telescoping Identity on `ℤ_{p^2} × ℤ_p` -/

/-- Canonical quotient ring homomorphism `ZMod (p ^ 2) →+* ZMod p`. -/
def zmodModP (p : ℕ) [NeZero p] : ZMod (p ^ 2) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)

theorem zmodModP_eq_natCast_val (p : ℕ) [NeZero p] (x : ZMod (p ^ 2)) :
    zmodModP p x = (x.val : ZMod p) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  exact map_natCast (zmodModP p) x.val

/-- Level-2 quotient ring homomorphism `ℤ[ℤ_{p^2}] →+* ℤ[ℤ_p]` induced by `zmodModP p`. -/
def projLevel2RingHom (p : ℕ) [NeZero p] : CycGroupRing (p ^ 2) →+* CycGroupRing p :=
  CycGroupRing.mapAddMonoidHom (zmodModP p).toAddMonoidHom

/-- Embedding `ZMod p → ZMod (p ^ 2)` via multiplication by `p` (`a ↦ p * a.val`). -/
def zmodLiftMulP (p : ℕ) [NeZero p] (a : ZMod p) : ZMod (p ^ 2) :=
  ((p * a.val : ℕ) : ZMod (p ^ 2))

theorem zmodLiftMulP_val (p : ℕ) [NeZero p] (a : ZMod p) :
    (zmodLiftMulP p a).val = p * a.val := by
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hlt : p * a.val < p ^ 2 := by
    rw [sq]
    exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt a) hp_pos
  exact ZMod.val_natCast_of_lt hlt

@[simp]
theorem zmodModP_zmodLiftMulP (p : ℕ) [NeZero p] (a : ZMod p) :
    zmodModP p (zmodLiftMulP p a) = 0 := by
  simp [zmodLiftMulP, zmodModP]

private def zmodSqFiberEquiv (p : ℕ) [NeZero p] :
    ZMod p × ZMod p ≃ ZMod (p ^ 2) where
  toFun ua := ((p * ua.1.val + ua.2.val : ℕ) : ZMod (p ^ 2))
  invFun x := (((x.val / p : ℕ) : ZMod p), ((x.val % p : ℕ) : ZMod p))
  left_inv := by
    rintro ⟨u, a⟩
    have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
    have hu_lt : u.val < p := ZMod.val_lt u
    have ha_lt : a.val < p := ZMod.val_lt a
    have hsum_lt : p * u.val + a.val < p ^ 2 := by
      have hle : u.val + 1 ≤ p := Nat.succ_le_of_lt hu_lt
      calc
        p * u.val + a.val < p * u.val + p := Nat.add_lt_add_left ha_lt _
        _ = p * (u.val + 1) := by ring
        _ ≤ p * p := Nat.mul_le_mul_left p hle
        _ = p ^ 2 := (sq p).symm
    have hval := ZMod.val_natCast_of_lt hsum_lt
    have hdiv : (p * u.val + a.val) / p = u.val := by
      rw [Nat.mul_add_div hp_pos, Nat.div_eq_of_lt ha_lt, add_zero]
    have hmod : (p * u.val + a.val) % p = a.val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha_lt]
    ext <;> dsimp only
    · rw [hval, hdiv, ZMod.natCast_zmod_val]
    · rw [hval, hmod, ZMod.natCast_zmod_val]
  right_inv x := by
    have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
    have hx_lt : x.val < p ^ 2 := ZMod.val_lt x
    have hq_lt : x.val / p < p := by
      rw [Nat.div_lt_iff_lt_mul hp_pos, ← sq]
      exact hx_lt
    have hr_lt : x.val % p < p := Nat.mod_lt x.val hp_pos
    dsimp only
    rw [ZMod.val_natCast_of_lt hq_lt, ZMod.val_natCast_of_lt hr_lt,
      Nat.div_add_mod, ZMod.natCast_zmod_val]

private theorem zmodSqFiberEquiv_eq (p : ℕ) [NeZero p] (u a : ZMod p) :
    zmodSqFiberEquiv p (u, a) = zmodLiftMulP p u + ((a.val : ℕ) : ZMod (p ^ 2)) := by
  dsimp only [zmodSqFiberEquiv, Equiv.coe_fn_mk, zmodLiftMulP]
  rw [Nat.cast_add]

private theorem zmodModP_zmodSqFiberEquiv (p : ℕ) [NeZero p] (u a : ZMod p) :
    zmodModP p (zmodSqFiberEquiv p (u, a)) = a := by
  rw [zmodSqFiberEquiv_eq, map_add, zmodModP_zmodLiftMulP, zero_add, map_natCast,
    ZMod.natCast_zmod_val]

private theorem pow_mul_zmodLiftMulP {K : Type*} [CommRing K] {p : ℕ} [NeZero p]
    {ω : K} (hω : ω ^ (p ^ 2) = 1) (α : ZMod (p ^ 2)) (a : ZMod p) :
    ω ^ (α * zmodLiftMulP p a).val = (ω ^ p) ^ (zmodModP p α * a).val := by
  have hω_mod : ∀ n : ℕ, ω ^ (n % p ^ 2) = ω ^ n := fun n => by
    conv_rhs => rw [← Nat.div_add_mod n (p ^ 2), pow_add, pow_mul, hω, one_pow, one_mul]
  have hζ_pow : (ω ^ p) ^ p = 1 := by rw [← pow_mul, ← sq, hω]
  have hζ_mod : ∀ n : ℕ, (ω ^ p) ^ (n % p) = (ω ^ p) ^ n := fun n => by
    conv_rhs => rw [← Nat.div_add_mod n p, pow_add, pow_mul, hζ_pow, one_pow, one_mul]
  have hval_mul : (zmodModP p α * a).val = (α.val * a.val) % p := by
    rw [zmodModP_eq_natCast_val, ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
  rw [ZMod.val_mul, hω_mod, zmodLiftMulP_val,
    show α.val * (p * a.val) = p * (α.val * a.val) by ring, pow_mul, hval_mul, hζ_mod]

theorem projLevel2RingHom_apply (p : ℕ) [NeZero p] (f : CycGroupRing (p ^ 2)) (a : ZMod p) :
    (projLevel2RingHom p f).fn a =
      ∑ c : ZMod p, f.fn (zmodLiftMulP p c + ((a.val : ℕ) : ZMod (p ^ 2))) := by
  dsimp only [projLevel2RingHom, CycGroupRing.mapAddMonoidHom, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk]
  rw [← Equiv.sum_comp (zmodSqFiberEquiv p), Fintype.sum_prod_type]
  have hmod_coe : ∀ c b : ZMod p,
      (zmodModP p).toAddMonoidHom (zmodSqFiberEquiv p (c, b)) = b :=
    zmodModP_zmodSqFiberEquiv p
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single a]
  · rw [hmod_coe c a, zmodSqFiberEquiv_eq]
    simp
  · intro b _ hba
    rw [hmod_coe c b]
    simp [hba]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ a))

/-- Two-level cyclotomic telescoping numerator on `ZMod (p ^ 2) × ZMod p` coupling a vertical
profile `U : ZMod p → ℤ`, `p` level-1 line profiles `Q₁ : ZMod p → CycGroupRing p`, and `p`
level-2 line profiles `Q₂ : ZMod p → CycGroupRing (p ^ 2)`. -/
def twoLevelNumerator (p : ℕ) [NeZero p]
    (U : ZMod p → ℤ)
    (Q₁ : ZMod p → CycGroupRing p)
    (Q₂ : ZMod p → CycGroupRing (p ^ 2))
    (g : ZMod (p ^ 2) × ZMod p) : ℤ :=
  let x₁ : ZMod p := zmodModP p g.1
  U g.2 +
    (∑ b : ZMod p, (Q₁ b).fn (x₁ + b * g.2)) +
    (∑ b : ZMod p,
      ((p : ℤ) * (Q₂ b).fn (g.1 + zmodLiftMulP p (b * g.2)) -
        (projLevel2RingHom p (Q₂ b)).fn x₁))

/-- Total sum of `twoLevelNumerator p U Q₁ Q₂` when every `Q₁ b` has zero augmentation. -/
theorem sum_twoLevelNumerator (p : ℕ) [NeZero p]
    (U : ZMod p → ℤ)
    (Q₁ : ZMod p → CycGroupRing p)
    (hQ₁ : ∀ b : ZMod p, ∑ z : ZMod p, (Q₁ b).fn z = 0)
    (Q₂ : ZMod p → CycGroupRing (p ^ 2)) :
    ∑ g : ZMod (p ^ 2) × ZMod p, twoLevelNumerator p U Q₁ Q₂ g =
      ((p : ℤ) ^ 2) * ∑ y : ZMod p, U y := by
  unfold twoLevelNumerator
  dsimp only
  simp_rw [Finset.sum_add_distrib]
  have hU : (∑ g : ZMod (p ^ 2) × ZMod p, U g.2) = ((p : ℤ) ^ 2) * ∑ y : ZMod p, U y := by
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_pow]
  have h1 : (∑ g : ZMod (p ^ 2) × ZMod p, ∑ b : ZMod p, (Q₁ b).fn (zmodModP p g.1 + b * g.2)) =
      0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [← Equiv.sum_comp (zmodSqFiberEquiv p), Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun c _ => ?_
    simp_rw [zmodModP_zmodSqFiberEquiv]
    rw [← Equiv.sum_comp (Equiv.subRight (b * y)) (fun a => (Q₁ b).fn (a + b * y))]
    have hshift : (∑ z : ZMod p, (Q₁ b).fn (Equiv.subRight (b * y) z + b * y)) =
        ∑ z : ZMod p, (Q₁ b).fn z := by
      refine Finset.sum_congr rfl fun z _ => ?_
      change (Q₁ b).fn (z - b * y + b * y) = (Q₁ b).fn z
      rw [sub_add_cancel]
    rw [hshift]
    exact hQ₁ b
  have h2 : (∑ g : ZMod (p ^ 2) × ZMod p,
      ∑ b : ZMod p, ((p : ℤ) * (Q₂ b).fn (g.1 + zmodLiftMulP p (b * g.2)) -
        (projLevel2RingHom p (Q₂ b)).fn (zmodModP p g.1))) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Finset.sum_sub_distrib, sub_eq_zero, Fintype.sum_prod_type]
    dsimp only
    rw [Finset.sum_comm]
    have hlhs : (∑ y : ZMod p, ∑ x : ZMod (p ^ 2),
        (p : ℤ) * (Q₂ b).fn (x + zmodLiftMulP p (b * y))) =
        ((p : ℤ) ^ 2) * ∑ z : ZMod (p ^ 2), (Q₂ b).fn z := by
      have hshift : ∀ y : ZMod p,
          (∑ x : ZMod (p ^ 2), (p : ℤ) * (Q₂ b).fn (x + zmodLiftMulP p (b * y))) =
            (p : ℤ) * ∑ z : ZMod (p ^ 2), (Q₂ b).fn z := fun y => by
        rw [← Finset.mul_sum,
          ← Equiv.sum_comp (Equiv.subRight (zmodLiftMulP p (b * y)))
            (fun x => (Q₂ b).fn (x + zmodLiftMulP p (b * y)))]
        congr 1
        refine Finset.sum_congr rfl fun z _ => ?_
        change (Q₂ b).fn (z - zmodLiftMulP p (b * y) + zmodLiftMulP p (b * y)) = (Q₂ b).fn z
        rw [sub_add_cancel]
      simp_rw [hshift, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      ring
    have hrhs : (∑ g : ZMod (p ^ 2) × ZMod p,
        (projLevel2RingHom p (Q₂ b)).fn (zmodModP p g.1)) =
        ((p : ℤ) ^ 2) * ∑ z : ZMod (p ^ 2), (Q₂ b).fn z := by
      rw [Fintype.sum_prod_type]
      dsimp only
      simp_rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      rw [← Finset.mul_sum]
      have hproj_sum : (∑ x : ZMod (p ^ 2), (projLevel2RingHom p (Q₂ b)).fn (zmodModP p x)) =
          (p : ℤ) * ∑ z : ZMod (p ^ 2), (Q₂ b).fn z := by
        rw [← Equiv.sum_comp (zmodSqFiberEquiv p), Fintype.sum_prod_type]
        simp_rw [zmodModP_zmodSqFiberEquiv]
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        congr 1
        have haug := CycGroupRing.evalRingHom_mapAddMonoidHom
          (zmodModP p).toAddMonoidHom (1 : ℤ) (one_pow p) (1 : ℤ) (one_pow (p ^ 2))
          (fun _ => by simp) (Q₂ b)
        dsimp only [CycGroupRing.evalRingHom, RingHom.coe_mk, MonoidHom.coe_mk,
          OneHom.coe_mk] at haug
        simp only [one_pow, mul_one] at haug
        exact haug
      rw [hproj_sum]
      ring
    rw [hlhs, hrhs]
  rw [hU, h1, h2, add_zero, add_zero]

/-- **Universal Two-Level Fourier Telescoping Evaluation Theorem on `ℤ_{p^2} × ℤ_p`**:
For any prime `p`, primitive `p^2`-th root of unity `ω` in a field `K` (with `ζ = ω ^ p`),
`U : ZMod p → ℤ`, zero-sum `Q₁ : ZMod p → CycGroupRing p`, and `Q₂ : ZMod p → CycGroupRing (p ^ 2)`,
the 2D Fourier transform of `twoLevelNumerator p U Q₁ Q₂` at `(α, β) : ZMod (p ^ 2) × ZMod p` is:
* if `zmodModP p α ≠ 0` (order-`p^2` character):
  `p^2 * evalRingHom (ω ^ α.val) _ (Q₂ ((zmodModP p α)⁻¹ * β))`,
* if `α = zmodLiftMulP p c` with `c ≠ 0` (order-`p` character):
  `p^2 * evalRingHom (ζ ^ c.val) _ (Q₁ (c⁻¹ * β))`,
* if `α = 0` (vertical or trivial character):
  `p^2 * ∑ y : ZMod p, (U y : K) * ζ ^ (β * y).val`. -/
theorem fourier_twoLevelNumerator {K : Type*} [Field K] {p : ℕ} [Fact p.Prime]
    {ω : K} (hω : IsPrimitiveRoot ω (p ^ 2))
    (U : ZMod p → ℤ)
    (Q₁ : ZMod p → CycGroupRing p)
    (hQ₁ : ∀ b : ZMod p, ∑ z : ZMod p, (Q₁ b).fn z = 0)
    (Q₂ : ZMod p → CycGroupRing (p ^ 2)) :
    let ζ : K := ω ^ p
    have hζ_pow : ζ ^ p = 1 := by dsimp [ζ]; rw [← pow_mul, ← sq, hω.pow_eq_one]
    (∀ (α : ZMod (p ^ 2)) (β : ZMod p),
      zmodModP p α ≠ 0 →
      (∑ g : ZMod (p ^ 2) × ZMod p,
        (twoLevelNumerator p U Q₁ Q₂ g : K) * ω ^ (α * g.1).val * ζ ^ (β * g.2).val) =
        ((p : K) ^ 2) * CycGroupRing.evalRingHom (ω ^ α.val)
          (by rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow])
          (Q₂ ((zmodModP p α)⁻¹ * β))) ∧
    (∀ (c β : ZMod p),
      c ≠ 0 →
      (∑ g : ZMod (p ^ 2) × ZMod p,
        (twoLevelNumerator p U Q₁ Q₂ g : K) *
          ω ^ (zmodLiftMulP p c * g.1).val * ζ ^ (β * g.2).val) =
        ((p : K) ^ 2) * CycGroupRing.evalRingHom (ζ ^ c.val)
          (by rw [← pow_mul, mul_comm, pow_mul, hζ_pow, one_pow])
          (Q₁ (c⁻¹ * β))) ∧
    (∀ β : ZMod p,
      (∑ g : ZMod (p ^ 2) × ZMod p,
        (twoLevelNumerator p U Q₁ Q₂ g : K) * ω ^ ((0 : ZMod (p ^ 2)) * g.1).val *
          ζ ^ (β * g.2).val) =
        ((p : K) ^ 2) * ∑ y : ZMod p, (U y : K) * ζ ^ (β * y).val) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  intro ζ hζ_pow
  have hζ : IsPrimitiveRoot ζ p := hω.pow (pow_pos hp.pos 2) (sq p)
  have hω_mod : ∀ n : ℕ, ω ^ (n % p ^ 2) = ω ^ n := fun n => by
    conv_rhs => rw [← Nat.div_add_mod n (p ^ 2), pow_add, pow_mul, hω.pow_eq_one,
      one_pow, one_mul]
  have hζ_mod : ∀ n : ℕ, ζ ^ (n % p) = ζ ^ n := fun n => by
    conv_rhs => rw [← Nat.div_add_mod n p, pow_add, pow_mul, hζ.pow_eq_one,
      one_pow, one_mul]
  let fibEquiv : ZMod p × ZMod p ≃ ZMod (p ^ 2) := zmodSqFiberEquiv p
  have hfib_eq : ∀ u a : ZMod p,
      fibEquiv (u, a) = zmodLiftMulP p u + ((a.val : ℕ) : ZMod (p ^ 2)) :=
    zmodSqFiberEquiv_eq p
  have hfib_mod : ∀ u a : ZMod p, zmodModP p (fibEquiv (u, a)) = a :=
    zmodModP_zmodSqFiberEquiv p
  have hsum_modP : ∀ (α : ZMod (p ^ 2)) (H : ZMod p → K),
      (∑ x : ZMod (p ^ 2), H (zmodModP p x) * ω ^ (α * x).val) =
        (if zmodModP p α = 0 then (p : K) else 0) *
          ∑ a : ZMod p, H a * ω ^ (α * ((a.val : ℕ) : ZMod (p ^ 2))).val := by
    intro α H
    rw [← Equiv.sum_comp fibEquiv, Fintype.sum_prod_type]
    have hsplit : ∀ u a : ZMod p,
        H (zmodModP p (fibEquiv (u, a))) * ω ^ (α * fibEquiv (u, a)).val =
          ζ ^ (zmodModP p α * u).val * (H a * ω ^ (α * ((a.val : ℕ) : ZMod (p ^ 2))).val) := by
      intro u a
      rw [hfib_mod, hfib_eq, mul_add, ZMod.val_add, hω_mod, pow_add,
        pow_mul_zmodLiftMulP hω.pow_eq_one α u]
      ring
    simp_rw [hsplit, ← Finset.mul_sum, ← Finset.sum_mul]
    congr 1
    simpa using sum_zmod_pow_isPrimitiveRoot hζ (zmodModP p α)
  refine ⟨?_, ?_, ?_⟩
  · -- Stratum 3: `zmodModP p α ≠ 0` (order-`p^2` characters)
    intro α β hα_bar
    unfold twoLevelNumerator
    dsimp only
    simp_rw [Int.cast_add, Int.cast_sum, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
      add_mul, Finset.sum_add_distrib]
    have hpart_U : (∑ g : ZMod (p ^ 2) × ZMod p,
        (U g.2 : K) * ω ^ (α * g.1).val * ζ ^ (β * g.2).val) = 0 := by
      rw [Fintype.sum_prod_type]
      dsimp only
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun y _ => ?_
      simp_rw [← Finset.sum_mul]
      have h0 := hsum_modP α (fun _ => (U y : K))
      simp only [hα_bar, ↓reduceIte, zero_mul] at h0
      rw [h0, zero_mul]
    have hpart_Q1 : (∑ g : ZMod (p ^ 2) × ZMod p,
        (∑ b : ZMod p, ((Q₁ b).fn (zmodModP p g.1 + b * g.2) : K)) *
          ω ^ (α * g.1).val * ζ ^ (β * g.2).val) = 0 := by
      rw [Fintype.sum_prod_type]
      dsimp only
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun y _ => ?_
      simp_rw [← Finset.sum_mul]
      have h0 := hsum_modP α (fun a => ∑ b : ZMod p, ((Q₁ b).fn (a + b * y) : K))
      simp only [hα_bar, ↓reduceIte, zero_mul] at h0
      rw [h0, zero_mul]
    rw [hpart_U, hpart_Q1, zero_add, zero_add]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hproj_zero : ∀ b : ZMod p,
        (∑ g : ZMod (p ^ 2) × ZMod p,
          ((projLevel2RingHom p (Q₂ b)).fn (zmodModP p g.1) : K) *
            ω ^ (α * g.1).val * ζ ^ (β * g.2).val) = 0 := fun b => by
      rw [Fintype.sum_prod_type]
      dsimp only
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun y _ => ?_
      simp_rw [← Finset.sum_mul]
      have h0 := hsum_modP α (fun a => ((projLevel2RingHom p (Q₂ b)).fn a : K))
      simp only [hα_bar, ↓reduceIte, zero_mul] at h0
      rw [h0, zero_mul]
    have hline_Q2 : ∀ b : ZMod p,
        (∑ g : ZMod (p ^ 2) × ZMod p,
          ((p : K) * ((Q₂ b).fn (g.1 + zmodLiftMulP p (b * g.2)) : K) -
            ((projLevel2RingHom p (Q₂ b)).fn (zmodModP p g.1) : K)) *
            ω ^ (α * g.1).val * ζ ^ (β * g.2).val) =
          if b = (zmodModP p α)⁻¹ * β then
            ((p : K) ^ 2) * CycGroupRing.evalRingHom (ω ^ α.val)
              (by rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]) (Q₂ b)
          else 0 := by
      intro b
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib, hproj_zero b, sub_zero, Fintype.sum_prod_type]
      dsimp only
      rw [Finset.sum_comm]
      have hshift_x : ∀ y : ZMod p,
          (∑ x : ZMod (p ^ 2),
            (p : K) * ((Q₂ b).fn (x + zmodLiftMulP p (b * y)) : K) *
              ω ^ (α * x).val * ζ ^ (β * y).val) =
            (p : K) * ζ ^ ((β - zmodModP p α * b) * y).val *
              CycGroupRing.evalRingHom (ω ^ α.val)
                (by rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]) (Q₂ b) := by
        intro y
        rw [← Equiv.sum_comp (Equiv.subRight (zmodLiftMulP p (b * y)))
          (fun x => (p : K) * ((Q₂ b).fn (x + zmodLiftMulP p (b * y)) : K) *
            ω ^ (α * x).val * ζ ^ (β * y).val)]
        dsimp only [CycGroupRing.evalRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        change (p : K) * ((Q₂ b).fn (z - zmodLiftMulP p (b * y) + zmodLiftMulP p (b * y)) : K) *
            ω ^ (α * (z - zmodLiftMulP p (b * y))).val * ζ ^ (β * y).val = _
        rw [sub_add_cancel]
        have hexp : ω ^ (α * (z - zmodLiftMulP p (b * y))).val * ζ ^ (β * y).val =
            (ω ^ α.val) ^ z.val * ζ ^ ((β - zmodModP p α * b) * y).val := by
          have hz : α * z = α * (z - zmodLiftMulP p (b * y)) + α * zmodLiftMulP p (b * y) := by
            rw [← mul_add, sub_add_cancel]
          have hmul1 : ω ^ (α * z).val =
              ω ^ (α * (z - zmodLiftMulP p (b * y))).val *
                ζ ^ (zmodModP p α * (b * y)).val := by
            rw [hz, ZMod.val_add, hω_mod, pow_add, pow_mul_zmodLiftMulP hω.pow_eq_one α (b * y)]
          have hmul2 : ζ ^ (zmodModP p α * (b * y)).val *
              ζ ^ ((β - zmodModP p α * b) * y).val = ζ ^ (β * y).val := by
            rw [← pow_add, ← hζ_mod, ← ZMod.val_add]
            congr 2
            ring
          have hpow_z : ω ^ (α * z).val = (ω ^ α.val) ^ z.val := by
            rw [ZMod.val_mul, hω_mod, pow_mul]
          calc
            ω ^ (α * (z - zmodLiftMulP p (b * y))).val * ζ ^ (β * y).val
              = ω ^ (α * (z - zmodLiftMulP p (b * y))).val *
                  (ζ ^ (zmodModP p α * (b * y)).val *
                    ζ ^ ((β - zmodModP p α * b) * y).val) := by rw [hmul2]
            _ = (ω ^ (α * (z - zmodLiftMulP p (b * y))).val *
                  ζ ^ (zmodModP p α * (b * y)).val) *
                  ζ ^ ((β - zmodModP p α * b) * y).val := by ring
            _ = (ω ^ α.val) ^ z.val * ζ ^ ((β - zmodModP p α * b) * y).val := by
                rw [← hmul1, hpow_z]
        calc
          (p : K) * ((Q₂ b).fn z : K) * ω ^ (α * (z - zmodLiftMulP p (b * y))).val *
              ζ ^ (β * y).val
            = (p : K) * ((Q₂ b).fn z : K) *
                (ω ^ (α * (z - zmodLiftMulP p (b * y))).val * ζ ^ (β * y).val) := by ring
          _ = (p : K) * ((Q₂ b).fn z : K) *
                ((ω ^ α.val) ^ z.val * ζ ^ ((β - zmodModP p α * b) * y).val) := by rw [hexp]
          _ = (p : K) * ζ ^ ((β - zmodModP p α * b) * y).val *
                (((Q₂ b).fn z : K) * (ω ^ α.val) ^ z.val) := by ring
      simp_rw [hshift_x, ← Finset.sum_mul, mul_comm (p : K), ← Finset.sum_mul,
        sum_zmod_pow_isPrimitiveRoot hζ (β - zmodModP p α * b)]
      have hcond : (β - zmodModP p α * b = 0) ↔ (b = (zmodModP p α)⁻¹ * β) := by
        constructor
        · intro h
          have h1 : zmodModP p α * b = β := (sub_eq_zero.mp h).symm
          rw [← h1, ← mul_assoc, inv_mul_cancel₀ hα_bar, one_mul]
        · intro h
          rw [h, ← mul_assoc, mul_inv_cancel₀ hα_bar, one_mul, sub_self]
      simp only [hcond]
      split_ifs <;> ring
    simp_rw [hline_Q2]
    rw [Finset.sum_eq_single ((zmodModP p α)⁻¹ * β)]
    · simp
    · intro b _ hb; simp [hb]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · -- Stratum 2: `α = zmodLiftMulP p c` with `c ≠ 0` (order-`p` characters)
    intro c β hc
    have hα_mod0 : zmodModP p (zmodLiftMulP p c) = 0 := zmodModP_zmodLiftMulP p c
    have hω_lift : ∀ x : ZMod (p ^ 2),
        ω ^ (zmodLiftMulP p c * x).val = ζ ^ (c * zmodModP p x).val := fun x => by
      rw [mul_comm (zmodLiftMulP p c) x, pow_mul_zmodLiftMulP hω.pow_eq_one x c, mul_comm]
    unfold twoLevelNumerator
    dsimp only
    simp_rw [Int.cast_add, Int.cast_sum, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
      add_mul, Finset.sum_add_distrib]
    have hpart_U : (∑ g : ZMod (p ^ 2) × ZMod p,
        (U g.2 : K) * ω ^ (zmodLiftMulP p c * g.1).val * ζ ^ (β * g.2).val) = 0 := by
      rw [Fintype.sum_prod_type]
      dsimp only
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [← Finset.sum_mul]
      have hx0 : (∑ x : ZMod (p ^ 2), (U y : K) * ω ^ (zmodLiftMulP p c * x).val) = 0 := by
        rw [hsum_modP (zmodLiftMulP p c) (fun _ => (U y : K))]
        simp only [hα_mod0, ↓reduceIte, hω_lift, map_natCast, ZMod.natCast_zmod_val]
        rw [← Finset.mul_sum, sum_zmod_pow_isPrimitiveRoot hζ c]
        simp [hc]
      rw [hx0, zero_mul]
    have hpart_Q2 : (∑ g : ZMod (p ^ 2) × ZMod p,
        (∑ b : ZMod p, ((p : K) * ((Q₂ b).fn (g.1 + zmodLiftMulP p (b * g.2)) : K) -
          ((projLevel2RingHom p (Q₂ b)).fn (zmodModP p g.1) : K))) *
          ω ^ (zmodLiftMulP p c * g.1).val * ζ ^ (β * g.2).val) = 0 := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b _ => ?_
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib, sub_eq_zero, Fintype.sum_prod_type, Fintype.sum_prod_type]
      dsimp only
      rw [Finset.sum_comm, @Finset.sum_comm _ _ (ZMod (p ^ 2))]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp_rw [← Finset.sum_mul, hω_lift]
      congr 1
      have hl : (∑ x : ZMod (p ^ 2),
          (p : K) * ((Q₂ b).fn (x + zmodLiftMulP p (b * y)) : K) *
            ζ ^ (c * zmodModP p x).val) =
          (p : K) * ∑ z : ZMod (p ^ 2), ((Q₂ b).fn z : K) * ζ ^ (c * zmodModP p z).val := by
        rw [← Equiv.sum_comp (Equiv.subRight (zmodLiftMulP p (b * y)))
          (fun x => (p : K) * ((Q₂ b).fn (x + zmodLiftMulP p (b * y)) : K) *
            ζ ^ (c * zmodModP p x).val), Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        change (p : K) * ((Q₂ b).fn (z - zmodLiftMulP p (b * y) + zmodLiftMulP p (b * y)) : K) *
            ζ ^ (c * zmodModP p (z - zmodLiftMulP p (b * y))).val = _
        simp only [sub_add_cancel, map_sub, zmodModP_zmodLiftMulP, sub_zero]
        ring
      have hr : (∑ x : ZMod (p ^ 2),
          ((projLevel2RingHom p (Q₂ b)).fn (zmodModP p x) : K) *
            ζ ^ (c * zmodModP p x).val) =
          (p : K) * ∑ z : ZMod (p ^ 2), ((Q₂ b).fn z : K) * ζ ^ (c * zmodModP p z).val := by
        rw [← Equiv.sum_comp fibEquiv, Fintype.sum_prod_type]
        simp_rw [hfib_mod, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        congr 1
        have heval := CycGroupRing.evalRingHom_mapAddMonoidHom
          (zmodModP p).toAddMonoidHom (ζ ^ c.val)
          (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow])
          (ω ^ (zmodLiftMulP p c).val)
          (by rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow])
          (fun z => by
            have h1 := hω_lift z
            rw [ZMod.val_mul, hω_mod, pow_mul] at h1
            rw [ZMod.val_mul, hζ_mod, pow_mul] at h1
            exact h1.symm)
          (Q₂ b)
        dsimp only [CycGroupRing.evalRingHom, RingHom.coe_mk, MonoidHom.coe_mk,
          OneHom.coe_mk] at heval
        have hlhs_eq : (∑ a : ZMod p,
            ((projLevel2RingHom p (Q₂ b)).fn a : K) * ζ ^ (c * a).val) =
            ∑ a : ZMod p,
              ((projLevel2RingHom p (Q₂ b)).fn a : K) * (ζ ^ c.val) ^ a.val := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [ZMod.val_mul, hζ_mod, pow_mul]
        have hrhs_eq : (∑ z : ZMod (p ^ 2),
            ((Q₂ b).fn z : K) * (ω ^ (zmodLiftMulP p c).val) ^ z.val) =
            ∑ z : ZMod (p ^ 2), ((Q₂ b).fn z : K) * ζ ^ (c * zmodModP p z).val := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [← pow_mul, ← hω_mod, ← ZMod.val_mul, hω_lift]
        rw [hlhs_eq]
        exact heval.trans hrhs_eq
      rw [hl, hr]
    rw [hpart_U, zero_add, hpart_Q2, add_zero]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hline_Q1 : ∀ b : ZMod p,
        (∑ g : ZMod (p ^ 2) × ZMod p,
          ((Q₁ b).fn (zmodModP p g.1 + b * g.2) : K) *
            ω ^ (zmodLiftMulP p c * g.1).val * ζ ^ (β * g.2).val) =
          if b = c⁻¹ * β then
            ((p : K) ^ 2) * CycGroupRing.evalRingHom (ζ ^ c.val)
              (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]) (Q₁ b)
          else 0 := by
      intro b
      rw [Fintype.sum_prod_type]
      dsimp only
      rw [Finset.sum_comm]
      have hstep_y : ∀ y : ZMod p,
          (∑ x : ZMod (p ^ 2),
            ((Q₁ b).fn (zmodModP p x + b * y) : K) *
              ω ^ (zmodLiftMulP p c * x).val * ζ ^ (β * y).val) =
            (p : K) * ζ ^ ((β - c * b) * y).val *
              CycGroupRing.evalRingHom (ζ ^ c.val)
                (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]) (Q₁ b) := by
        intro y
        simp_rw [← Finset.sum_mul, hsum_modP (zmodLiftMulP p c) (fun a => ((Q₁ b).fn (a + b * y) : K))]
        simp only [hα_mod0, ↓reduceIte, hω_lift, map_natCast, ZMod.natCast_zmod_val]
        rw [← Equiv.sum_comp (Equiv.subRight (b * y))
          (fun z : ZMod p => ((Q₁ b).fn (z + b * y) : K) * ζ ^ (c * z).val)]
        dsimp only [CycGroupRing.evalRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
        have hsub_y : (∑ z : ZMod p,
            ((Q₁ b).fn (Equiv.subRight (b * y) z + b * y) : K) *
              ζ ^ (c * Equiv.subRight (b * y) z).val) =
            ∑ z : ZMod p, ((Q₁ b).fn z : K) * ζ ^ (c * (z - b * y)).val := by
          refine Finset.sum_congr rfl fun z _ => ?_
          change ((Q₁ b).fn (z - b * y + b * y) : K) * ζ ^ (c * (z - b * y)).val = _
          rw [sub_add_cancel]
        rw [hsub_y, mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        have hexp : ζ ^ (c * (z - b * y)).val * ζ ^ (β * y).val =
            (ζ ^ c.val) ^ z.val * ζ ^ ((β - c * b) * y).val := by
          rw [← pow_add, ← hζ_mod, ← ZMod.val_add,
            show c * (z - b * y) + β * y = c * z + (β - c * b) * y by ring,
            ZMod.val_add, hζ_mod, pow_add, ZMod.val_mul, hζ_mod, pow_mul]
        calc
          (p : K) * (((Q₁ b).fn z : K) * ζ ^ (c * (z - b * y)).val * ζ ^ (β * y).val)
            = (p : K) * ((Q₁ b).fn z : K) * (ζ ^ (c * (z - b * y)).val * ζ ^ (β * y).val) := by
                ring
          _ = (p : K) * ((Q₁ b).fn z : K) *
                ((ζ ^ c.val) ^ z.val * ζ ^ ((β - c * b) * y).val) := by rw [hexp]
          _ = (p : K) * ζ ^ ((β - c * b) * y).val *
                (((Q₁ b).fn z : K) * (ζ ^ c.val) ^ z.val) := by ring
      simp_rw [hstep_y, ← Finset.sum_mul, mul_comm (p : K), ← Finset.sum_mul,
        sum_zmod_pow_isPrimitiveRoot hζ (β - c * b)]
      have hcond : (β - c * b = 0) ↔ (b = c⁻¹ * β) := by
        constructor
        · intro h
          have h1 : c * b = β := (sub_eq_zero.mp h).symm
          rw [← h1, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
        · intro h
          rw [h, ← mul_assoc, mul_inv_cancel₀ hc, one_mul, sub_self]
      simp only [hcond]
      split_ifs <;> ring
    simp_rw [hline_Q1]
    rw [Finset.sum_eq_single (c⁻¹ * β)]
    · simp
    · intro b _ hb; simp [hb]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · -- Stratum 0 & 1: `α = 0` (vertical and trivial characters)
    intro β
    unfold twoLevelNumerator
    dsimp only
    simp_rw [zero_mul, ZMod.val_zero, pow_zero, mul_one, Int.cast_add, Int.cast_sum,
      Int.cast_sub, Int.cast_mul, Int.cast_natCast, add_mul, Finset.sum_add_distrib]
    have hU : (∑ g : ZMod (p ^ 2) × ZMod p, (U g.2 : K) * ζ ^ (β * g.2).val) =
        ((p : K) ^ 2) * ∑ y : ZMod p, (U y : K) * ζ ^ (β * y).val := by
      rw [Fintype.sum_prod_type]
      dsimp only
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_pow]
    have h1 : (∑ g : ZMod (p ^ 2) × ZMod p,
        (∑ b : ZMod p, ((Q₁ b).fn (zmodModP p g.1 + b * g.2) : K)) * ζ ^ (β * g.2).val) = 0 := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [Fintype.sum_prod_type]
      dsimp only
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [← Finset.sum_mul, ← Equiv.sum_comp fibEquiv, Fintype.sum_prod_type]
      simp_rw [hfib_mod]
      have h0 : ∀ u : ZMod p, (∑ a : ZMod p, ((Q₁ b).fn (a + b * y) : K)) = 0 := fun _ => by
        rw [← Equiv.sum_comp (Equiv.subRight (b * y))
          (fun z : ZMod p => ((Q₁ b).fn (z + b * y) : K))]
        have hshift : (∑ z : ZMod p, ((Q₁ b).fn (Equiv.subRight (b * y) z + b * y) : K)) =
            ∑ z : ZMod p, ((Q₁ b).fn z : K) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          change ((Q₁ b).fn (z - b * y + b * y) : K) = ((Q₁ b).fn z : K)
          rw [sub_add_cancel]
        rw [hshift, ← Int.cast_sum, hQ₁ b, Int.cast_zero]
      rw [Finset.sum_eq_zero (fun u _ => h0 u), zero_mul]
    have h2 : (∑ g : ZMod (p ^ 2) × ZMod p,
        (∑ b : ZMod p, ((p : K) * ((Q₂ b).fn (g.1 + zmodLiftMulP p (b * g.2)) : K) -
          ((projLevel2RingHom p (Q₂ b)).fn (zmodModP p g.1) : K))) * ζ ^ (β * g.2).val) = 0 := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [Fintype.sum_prod_type]
      dsimp only
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [← Finset.sum_mul, Finset.sum_sub_distrib]
      have hl : (∑ x : ZMod (p ^ 2),
          (p : K) * ((Q₂ b).fn (x + zmodLiftMulP p (b * y)) : K)) =
          (p : K) * ∑ z : ZMod (p ^ 2), ((Q₂ b).fn z : K) := by
        rw [← Finset.mul_sum,
          ← Equiv.sum_comp (Equiv.subRight (zmodLiftMulP p (b * y)))
            (fun z : ZMod (p ^ 2) => ((Q₂ b).fn (z + zmodLiftMulP p (b * y)) : K))]
        congr 1
        refine Finset.sum_congr rfl fun z _ => ?_
        change ((Q₂ b).fn (z - zmodLiftMulP p (b * y) + zmodLiftMulP p (b * y)) : K) =
          ((Q₂ b).fn z : K)
        rw [sub_add_cancel]
      have hr : (∑ x : ZMod (p ^ 2),
          ((projLevel2RingHom p (Q₂ b)).fn (zmodModP p x) : K)) =
          (p : K) * ∑ z : ZMod (p ^ 2), ((Q₂ b).fn z : K) := by
        rw [← Equiv.sum_comp fibEquiv, Fintype.sum_prod_type]
        simp_rw [hfib_mod]
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        congr 1
        have haug := CycGroupRing.evalRingHom_mapAddMonoidHom
          (zmodModP p).toAddMonoidHom (1 : ℤ) (one_pow p) (1 : ℤ) (one_pow (p ^ 2))
          (fun _ => by simp) (Q₂ b)
        dsimp only [CycGroupRing.evalRingHom, RingHom.coe_mk, MonoidHom.coe_mk,
          OneHom.coe_mk] at haug
        simp only [one_pow, mul_one] at haug
        rw [← Int.cast_sum, ← Int.cast_sum]
        exact congrArg (Int.cast : ℤ → K) haug
      rw [hl, hr, sub_self, zero_mul]
    rw [hU, h1, h2, add_zero, add_zero]

end TruthMines.MixedAbelianGroupDeterminants
