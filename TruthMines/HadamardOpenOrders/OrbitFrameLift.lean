module

public import Mathlib.Tactic.NormNum.Prime
public import TruthMines.HadamardOpenOrders.SignedAutomorphisms

/-!
# Paley-Quaternion Odd Orbit Frames and Block-Circulant Automorphism Lifts

This module resolves `OddOrbitFrameOrder2676Exists` positively and characterizes the exact lifting
obstruction between `t × t` odd orbit frames and order-`(t * p)` Hadamard matrices admitting a
nontrivial order-`p` signed automorphism:

1. **Block-Diagonal Quaternion × Hadamard Odd-Frame Construction**:
   For any `4 × 4` integer matrix `Q` satisfying `Q * Qᵀ = m • I₄` whose four row sums are odd
   integers and any order-`12` Hadamard matrix `H`, the `12 × 12` product
   `A = diag(Q, Q, Q) * H` has all odd entries and satisfies `A * Aᵀ = (12 * m) • I₁₂`.
   Instantiating `Q` with the norm-`223` left-quaternion matrix `L(14, 5, 1, 1)`
   (`14^2 + 5^2 + 1^2 + 1^2 = 223`) and `H` with the Paley order-`12` Hadamard matrix
   (`paleyHadamardOrder12`) explicitly constructs a `12 × 12` all-odd integer matrix `A` with
   `A * Aᵀ = 2676 • I₁₂`.
2. **Exact Block-Circulant Lift Equivalence (`1 ≤ t < p`, `p` odd prime)**:
   An order-`(t * p)` Hadamard matrix admitting a nontrivial order-`p` signed automorphism exists
   if and only if some `t × t` all-odd orbit frame `A` (`A * Aᵀ = (t * p) • I_t`) lifts to a
   `t × t` family of length-`p` `{±1}` cyclic blocks `B` (`∑_x B_{i,j}(x) = A_{i,j}`) whose
   periodic row cross-correlations vanish off `(i = j, d = 0)`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.HadamardOpenOrders

open scoped Matrix BigOperators

/-- `IsOddOrbitFrame t m A` asserts that `A` is a `t × t` matrix of odd integers satisfying
`A * Aᵀ = (t * m) • I_t`. -/
def IsOddOrbitFrame (t m : ℕ) (A : Matrix (Fin t) (Fin t) ℤ) : Prop :=
  (∀ i j : Fin t, Odd (A i j)) ∧
  A * A.transpose = ((t * m : ℕ) : ℤ) • (1 : Matrix (Fin t) (Fin t) ℤ)

/-- Three-copy `12 × 12` block-diagonal matrix `diag(Q, Q, Q)` built from a `4 × 4` matrix `Q`. -/
def blockDiagThree (Q : Matrix (Fin 4) (Fin 4) ℤ) : Matrix (Fin 12) (Fin 12) ℤ :=
  fun i j =>
    if i.1 / 4 = j.1 / 4 then
      Q ⟨i.1 % 4, Nat.mod_lt _ (by decide)⟩ ⟨j.1 % 4, Nat.mod_lt _ (by decide)⟩
    else
      0

private def blockFourEquiv : Fin 3 × Fin 4 ≃ Fin 12 where
  toFun p := ⟨4 * p.1.1 + p.2.1, by omega⟩
  invFun k := (⟨k.1 / 4, by omega⟩, ⟨k.1 % 4, by omega⟩)
  left_inv p := by
    rcases p with ⟨b, r⟩
    apply Prod.ext <;> ext <;> dsimp <;> omega
  right_inv k := by
    ext
    dsimp
    omega

private lemma blockDiagThree_apply_equiv (Q : Matrix (Fin 4) (Fin 4) ℤ)
    (i : Fin 12) (b : Fin 3) (r : Fin 4) :
    blockDiagThree Q i (blockFourEquiv (b, r)) =
      if i.1 / 4 = b.1 then Q ⟨i.1 % 4, Nat.mod_lt _ (by decide)⟩ r else 0 := by
  unfold blockDiagThree blockFourEquiv
  dsimp
  have hdiv : (4 * b.1 + r.1) / 4 = b.1 := by omega
  have hmod : (4 * b.1 + r.1) % 4 = r.1 := by omega
  have hr : (⟨(4 * b.1 + r.1) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = r := by
    ext
    exact hmod
  simp only [hdiv, hr]

theorem blockDiagThree_mul_transpose {m : ℕ} {Q : Matrix (Fin 4) (Fin 4) ℤ}
    (hQ : Q * Q.transpose = (m : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ)) :
    blockDiagThree Q * (blockDiagThree Q).transpose =
      (m : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [← Equiv.sum_comp blockFourEquiv, Fintype.sum_prod_type]
  simp_rw [blockDiagThree_apply_equiv]
  by_cases hblk : i.1 / 4 = j.1 / 4
  · let b₀ : Fin 3 := ⟨i.1 / 4, by omega⟩
    rw [Finset.sum_eq_single b₀]
    · have hb_i : i.1 / 4 = b₀.1 := rfl
      have hb_j : j.1 / 4 = b₀.1 := hblk.symm
      simp only [hb_i, hb_j, ↓reduceIte]
      let i' : Fin 4 := ⟨i.1 % 4, Nat.mod_lt _ (by decide)⟩
      let j' : Fin 4 := ⟨j.1 % 4, Nat.mod_lt _ (by decide)⟩
      have hQij := congr_fun (congr_fun hQ i') j'
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero] at hQij ⊢
      have heq_iff : (i' = j') ↔ (i = j) := by
        constructor
        · intro h
          have hm : i.1 % 4 = j.1 % 4 := congr_arg Fin.val h
          ext
          omega
        · intro h
          subst h
          rfl
      simp only [heq_iff] at hQij
      exact hQij
    · intro b _ hb
      have hbi : i.1 / 4 ≠ b.1 := fun h => hb (Fin.ext h.symm)
      simp [hbi]
    · intro h
      exact False.elim (h (Finset.mem_univ b₀))
  · have hzero : ∀ b : Fin 3,
        (∑ r : Fin 4,
          (if i.1 / 4 = b.1 then Q ⟨i.1 % 4, Nat.mod_lt _ (by decide)⟩ r else 0) *
          (if j.1 / 4 = b.1 then Q ⟨j.1 % 4, Nat.mod_lt _ (by decide)⟩ r else 0)) = 0 := by
      intro b
      by_cases hbi : i.1 / 4 = b.1
      · have hbj : j.1 / 4 ≠ b.1 := fun h => hblk (hbi.trans h.symm)
        simp [hbj]
      · simp [hbi]
    have hij : i ≠ j := fun h => hblk (h ▸ rfl)
    simp only [Matrix.smul_apply, Matrix.one_apply, hij, ↓reduceIte, smul_zero]
    exact Finset.sum_eq_zero (fun b _ => hzero b)

/-- **General Block-Diagonal × Order-`12` Hadamard Odd-Frame Theorem**:
whenever `Q` is a `4 × 4` integer matrix with `Q * Qᵀ = m • I₄` and odd row sums, and `H` is any
order-`12` Hadamard matrix, `diag(Q, Q, Q) * H` is a `12 × 12` all-odd integer frame satisfying
`A * Aᵀ = (12 * m) • I₁₂`. -/
theorem blockDiagThree_mul_hadamard_isOddOrbitFrame {m : ℕ}
    {Q : Matrix (Fin 4) (Fin 4) ℤ}
    (hQ_orth : Q * Q.transpose = (m : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ))
    (hQ_odd : ∀ r : Fin 4, Odd (∑ c : Fin 4, Q r c))
    {H : Matrix (Fin 12) (Fin 12) ℤ} (hH : IsHadamardMatrix 12 H) :
    IsOddOrbitFrame 12 m (blockDiagThree Q * H) := by
  refine ⟨?_, ?_⟩
  · intro i j
    simp only [Matrix.mul_apply]
    rw [← Equiv.sum_comp blockFourEquiv, Fintype.sum_prod_type]
    simp_rw [blockDiagThree_apply_equiv]
    let b₀ : Fin 3 := ⟨i.1 / 4, by omega⟩
    let i' : Fin 4 := ⟨i.1 % 4, Nat.mod_lt _ (by decide)⟩
    rw [Finset.sum_eq_single b₀]
    · have hb_i : i.1 / 4 = b₀.1 := rfl
      simp only [hb_i, ↓reduceIte]
      have hdvd : (2 : ℤ) ∣
          (∑ r : Fin 4, (Q i' r * H (blockFourEquiv (b₀, r)) j - Q i' r)) := by
        refine Finset.dvd_sum (fun r _ => ?_)
        refine (hH.1 (blockFourEquiv (b₀, r)) j).elim (fun h1 => ?_) (fun hm1 => ?_)
        · rw [h1]
          exact ⟨0, by ring⟩
        · rw [hm1]
          exact ⟨-Q i' r, by ring⟩
      rw [Finset.sum_sub_distrib] at hdvd
      rcases hQ_odd i' with ⟨k₁, hk₁⟩
      rcases hdvd with ⟨k₂, hk₂⟩
      exact ⟨k₁ + k₂, by linarith⟩
    · intro b _ hb
      have hbi : i.1 / 4 ≠ b.1 := fun h => hb (Fin.ext h.symm)
      simp [hbi]
    · intro h
      exact False.elim (h (Finset.mem_univ b₀))
  · calc (blockDiagThree Q * H) * (blockDiagThree Q * H).transpose
        = blockDiagThree Q * (H * H.transpose) * (blockDiagThree Q).transpose := by
            rw [Matrix.transpose_mul]
            simp only [Matrix.mul_assoc]
      _ = blockDiagThree Q * (((12 : ℕ) : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ)) *
            (blockDiagThree Q).transpose := by rw [hH.2]
      _ = ((12 : ℕ) : ℤ) • (blockDiagThree Q * (blockDiagThree Q).transpose) := by
            rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      _ = ((12 : ℕ) : ℤ) • ((m : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ)) := by
            rw [blockDiagThree_mul_transpose hQ_orth]
      _ = ((12 * m : ℕ) : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ) := by
            rw [smul_smul]
            push_cast
            rfl

/-! ## Explicit Order-`2676` Witness from Norm-`223` Quaternion and Paley Order-`12` Hadamard Matrix -/

/-- Left-multiplication integer quaternion matrix `L(14, 5, 1, 1)` of norm
`14^2 + 5^2 + 1^2 + 1^2 = 223`, satisfying `Q * Qᵀ = 223 • I₄` with odd row sums `7, 19, 11, 19`. -/
def quaternionFrame223 : Matrix (Fin 4) (Fin 4) ℤ :=
  fun i j =>
    ![![(14 : ℤ), -5, -1, -1],
      ![5, 14, -1, 1],
      ![1, 1, 14, -5],
      ![1, -1, 5, 14]] i j

theorem quaternionFrame223_mul_transpose :
    quaternionFrame223 * quaternionFrame223.transpose =
      (223 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  have h : ∀ i j : Fin 4,
      (∑ k : Fin 4, quaternionFrame223 i k * quaternionFrame223 j k) =
        if i = j then (223 : ℤ) else 0 := by decide
  ext i j
  simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h i j

theorem quaternionFrame223_row_sum_odd :
    ∀ r : Fin 4, Odd (∑ c : Fin 4, quaternionFrame223 r c) := by
  have h : ∀ r : Fin 4, (∑ c : Fin 4, quaternionFrame223 r c) % 2 = 1 := by decide
  intro r
  exact Int.odd_iff.mpr (h r)

/-- Quadratic character (Legendre symbol) modulo `11`, taking `+1` on `{1, 3, 4, 5, 9}` and `-1`
on `{2, 6, 7, 8, 10}`. -/
def legendreEleven (x : ℕ) : ℤ :=
  let r := x % 11
  if r = 0 then 0
  else if r = 1 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 9 then 1
  else -1

/-- Paley Type-I Hadamard matrix of order `12 = 11 + 1` built from quadratic residues modulo `11`. -/
def paleyHadamardOrder12 : Matrix (Fin 12) (Fin 12) ℤ :=
  fun i j =>
    if i.1 = 0 then 1
    else if j.1 = 0 then -1
    else if i.1 = j.1 then 1
    else legendreEleven (j.1 + 11 - i.1)

theorem paleyHadamardOrder12_isHadamard : IsHadamardMatrix 12 paleyHadamardOrder12 := by
  have hpm_b :
      ((List.finRange 12).all fun i =>
        (List.finRange 12).all fun j =>
          decide (paleyHadamardOrder12 i j = 1 ∨ paleyHadamardOrder12 i j = -1)) = true := by
    decide
  have hpm : ∀ i j : Fin 12,
      paleyHadamardOrder12 i j = 1 ∨ paleyHadamardOrder12 i j = -1 := by
    intro i j
    have hi := (List.all_eq_true.mp hpm_b) i (List.mem_finRange i)
    have hj := (List.all_eq_true.mp hi) j (List.mem_finRange j)
    exact of_decide_eq_true hj
  have horth_b :
      ((List.finRange 12).all fun i =>
        (List.finRange 12).all fun j =>
          decide ((∑ k : Fin 12, paleyHadamardOrder12 i k * paleyHadamardOrder12 j k) =
            if i = j then (12 : ℤ) else 0)) = true := by
    decide
  have horth : ∀ i j : Fin 12,
      (∑ k : Fin 12, paleyHadamardOrder12 i k * paleyHadamardOrder12 j k) =
        if i = j then (12 : ℤ) else 0 := by
    intro i j
    have hi := (List.all_eq_true.mp horth_b) i (List.mem_finRange i)
    have hj := (List.all_eq_true.mp hi) j (List.mem_finRange j)
    exact of_decide_eq_true hj
  refine ⟨hpm, ?_⟩
  ext i j
  simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using horth i j

/-- Explicit `12 × 12` all-odd integer matrix `A = diag(Q, Q, Q) * H₁₂` satisfying
`A * Aᵀ = 2676 • I₁₂`. -/
def paleyQuaternionOrbitFrame2676 : Matrix (Fin 12) (Fin 12) ℤ :=
  blockDiagThree quaternionFrame223 * paleyHadamardOrder12

theorem paleyQuaternionOrbitFrame2676_isOddOrbitFrame :
    IsOddOrbitFrame 12 223 paleyQuaternionOrbitFrame2676 :=
  blockDiagThree_mul_hadamard_isOddOrbitFrame
    quaternionFrame223_mul_transpose
    quaternionFrame223_row_sum_odd
    paleyHadamardOrder12_isHadamard

/-! ## Block-Circulant `{±1}` Lifts and Prime Automorphism Equivalence -/

/-- A `t × t` family of length-`p` `{±1}` cyclic blocks `B : Fin t → Fin t → Fin p → ℤ` lifts the
`t × t` integer orbit frame `A` to an order-`(t * p)` block-circulant Hadamard realization when all
block entries lie in `{1, -1}`, block sums match `A`, and periodic row cross-correlations vanish
off `(i = j, d = 0)`. -/
def IsBlockCirculantHadamardLift (t p : ℕ) (hp : 0 < p)
    (A : Matrix (Fin t) (Fin t) ℤ) (B : Fin t → Fin t → Fin p → ℤ) : Prop :=
  (∀ i j : Fin t, ∀ x : Fin p, B i j x = 1 ∨ B i j x = -1) ∧
  (∀ i j : Fin t, ∑ x : Fin p, B i j x = A i j) ∧
  (∀ (i j : Fin t) (d : Fin p),
    (∑ k : Fin t, ∑ x : Fin p,
      B i k x * B j k ⟨(x.1 + d.1) % p, Nat.mod_lt _ hp⟩) =
    if i = j ∧ d.1 = 0 then ((t * p : ℕ) : ℤ) else 0)

private def cyclicAddEquiv {p : ℕ} (hp : 0 < p) (d : Fin p) : Fin p ≃ Fin p where
  toFun x := ⟨(x.1 + d.1) % p, Nat.mod_lt _ hp⟩
  invFun y := ⟨(y.1 + (p - d.1)) % p, Nat.mod_lt _ hp⟩
  left_inv x := by
    ext
    dsimp
    rw [Nat.mod_add_mod]
    have hadd : x.1 + d.1 + (p - d.1) = x.1 + p := by
      have := d.2
      omega
    rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt x.2]
  right_inv y := by
    ext
    dsimp
    rw [Nat.mod_add_mod]
    have hadd : y.1 + (p - d.1) + d.1 = y.1 + p := by
      have := d.2
      omega
    rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt y.2]

/-- Every `{±1}` block-circulant Hadamard lift of odd block length `p` automatically forces its
block-sum matrix `A` to be an all-odd orbit frame (`A * Aᵀ = (t * p) • I_t`). -/
theorem isOddOrbitFrame_of_blockCirculantHadamardLift {t p : ℕ} (hp : 0 < p) (hpOdd : Odd p)
    {A : Matrix (Fin t) (Fin t) ℤ} {B : Fin t → Fin t → Fin p → ℤ}
    (hlift : IsBlockCirculantHadamardLift t p hp A B) :
    IsOddOrbitFrame t p A := by
  refine ⟨?_, ?_⟩
  · intro i j
    rw [← hlift.2.1 i j]
    let M : Matrix Unit (Fin p) ℤ := fun _ x => B i j x
    have hM : IsPmOneMatrix M := fun _ x => hlift.1 i j x
    exact hM.odd_sum_of_odd_card () Finset.univ (by simpa using hpOdd)
  · ext i j
    have hsum_d :
        (∑ d : Fin p, ∑ k : Fin t, ∑ x : Fin p,
          B i k x * B j k ⟨(x.1 + d.1) % p, Nat.mod_lt _ hp⟩) =
        ∑ d : Fin p, (if i = j ∧ d.1 = 0 then ((t * p : ℕ) : ℤ) else 0) :=
      Finset.sum_congr rfl (fun d _ => hlift.2.2 i j d)
    have hrhs :
        (∑ d : Fin p, (if i = j ∧ d.1 = 0 then ((t * p : ℕ) : ℤ) else 0)) =
          (((t * p : ℕ) : ℤ) • (1 : Matrix (Fin t) (Fin t) ℤ)) i j := by
      by_cases hij : i = j
      · subst hij
        rw [Finset.sum_eq_single (⟨0, hp⟩ : Fin p)]
        · simp
        · intro d _ hd
          have hd0 : d.1 ≠ 0 := fun h => hd (Fin.ext h)
          simp [hd0]
        · intro h
          exact False.elim (h (Finset.mem_univ _))
      · simp [hij]
    have hlhs :
        (∑ d : Fin p, ∑ k : Fin t, ∑ x : Fin p,
          B i k x * B j k ⟨(x.1 + d.1) % p, Nat.mod_lt _ hp⟩) =
        (A * A.transpose) i j := by
      rw [Finset.sum_comm]
      calc ∑ k : Fin t, ∑ d : Fin p, ∑ x : Fin p,
            B i k x * B j k ⟨(x.1 + d.1) % p, Nat.mod_lt _ hp⟩
          = ∑ k : Fin t, ∑ x : Fin p, ∑ d : Fin p,
              B i k x * B j k ⟨(x.1 + d.1) % p, Nat.mod_lt _ hp⟩ :=
              Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ k : Fin t, ∑ x : Fin p,
              B i k x * (∑ d : Fin p, B j k (cyclicAddEquiv hp x d)) := by
              refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun x _ => ?_))
              rw [← Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl (fun d _ => ?_)
              congr 1
              ext
              dsimp [cyclicAddEquiv]
              rw [Nat.add_comm]
        _ = ∑ k : Fin t, ∑ x : Fin p, B i k x * A j k := by
              refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun x _ => ?_))
              rw [Equiv.sum_comp (cyclicAddEquiv hp x), hlift.2.1 j k]
        _ = ∑ k : Fin t, A i k * A j k := by
              refine Finset.sum_congr rfl (fun k _ => ?_)
              rw [← Finset.sum_mul, hlift.2.1 i k]
        _ = (A * A.transpose) i j := by
              simp [Matrix.mul_apply, Matrix.transpose_apply]
    rw [← hlhs, hsum_d, hrhs]

private lemma perm_pow_mod {n p : ℕ} {σ : Equiv.Perm (Fin n)} (hσp : σ ^ p = 1) (m : ℕ) :
    σ ^ (m % p) = σ ^ m := by
  have hdiv := (Nat.div_add_mod m p).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, hσp, one_pow, one_mul]

/-- **Forward Block-Circulant Reduction**:
if `p` is an odd prime with `1 ≤ t < p` and `H` is a Hadamard matrix of order `t * p` admitting a
nontrivial order-`p` signed automorphism, then `H` induces an all-odd `t × t` orbit frame `A` and
a compatible `{±1}` block-circulant Hadamard lift `B` of `A`. -/
theorem exists_blockCirculantHadamardLift_of_prime_automorphism {t p : ℕ}
    (hp : Nat.Prime p) (hpOdd : Odd p) (ht_pos : 1 ≤ t) (ht_lt : t < p)
    {H : Matrix (Fin (t * p)) (Fin (t * p)) ℤ} (hH : IsHadamardMatrix (t * p) H)
    {R C : SignedPerm (t * p)} (haut : IsSignedAutomorphism H R C)
    (hRp : R ^ p = 1) (hCp : C ^ p = 1) (hne : R ≠ 1 ∨ C ≠ 1) :
    ∃ (A : Matrix (Fin t) (Fin t) ℤ) (B : Fin t → Fin t → Fin p → ℤ),
      IsOddOrbitFrame t p A ∧ IsBlockCirculantHadamardLift t p hp.pos A B := by
  have hn : 0 < t * p := Nat.mul_pos ht_pos hp.pos
  rcases exists_unsignedPrimeAutData hn hp hpOdd hH haut hRp hCp hne with ⟨D, _, _⟩
  have hb := D.fixedPoints_bounds hp
  dsimp only at hb
  rcases hb with ⟨_, hdvd, hfp_le⟩
  have hf_le_t : fixedPointCount D.σR ≤ t := Nat.le_of_mul_le_mul_right hfp_le hp.pos
  have hf_lt_p : fixedPointCount D.σR < p := lt_of_le_of_lt hf_le_t ht_lt
  have hf_zero : fixedPointCount D.σR = 0 := by
    by_contra hf_ne
    have hf_pos : 0 < fixedPointCount D.σR := Nat.pos_of_ne_zero hf_ne
    have hdvd_tp : p ∣ t * p := dvd_mul_left p t
    have hsub_le : fixedPointCount D.σR ≤ t * p := by
      have : fixedPointCount D.σR * 1 ≤ fixedPointCount D.σR * p :=
        Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hp.pos)
      omega
    have hdvd_f : p ∣ fixedPointCount D.σR := by
      have hadd : t * p = (t * p - fixedPointCount D.σR) + fixedPointCount D.σR :=
        (Nat.sub_add_cancel hsub_le).symm
      exact (Nat.dvd_add_right hdvd).mp (hadd ▸ hdvd_tp)
    exact Nat.not_dvd_of_pos_of_lt hf_pos hf_lt_p hdvd_f
  have hfC_zero : fixedPointCount D.σC = 0 := D.hfix_eq.symm.trans hf_zero
  have hpartR := movingOrbitReps_partition hp D.hσR_pow
  have hpartC := movingOrbitReps_partition hp D.hσC_pow
  have hmovR_card : (movingFinset D.σR).card = t * p := by
    have := fixedPointCount_add_moving_card D.σR
    omega
  have hmovC_card : (movingFinset D.σC).card = t * p := by
    have := fixedPointCount_add_moving_card D.σC
    omega
  have hrepsR_card : (movingOrbitReps hp.pos D.σR).card = t :=
    Nat.eq_of_mul_eq_mul_right hp.pos (hmovR_card ▸ hpartR.2.2.2).symm
  have hrepsC_card : (movingOrbitReps hp.pos D.σC).card = t :=
    Nat.eq_of_mul_eq_mul_right hp.pos (hmovC_card ▸ hpartC.2.2.2).symm
  let eR : Fin t ≃ ↥(movingOrbitReps hp.pos D.σR) :=
    Fintype.equivOfCardEq (by simp [hrepsR_card])
  let eC : Fin t ≃ ↥(movingOrbitReps hp.pos D.σC) :=
    Fintype.equivOfCardEq (by simp [hrepsC_card])
  have hinj_orb : ∀ (σ : Equiv.Perm (Fin (t * p))) (hσp : σ ^ p = 1)
      (hpart : (∀ r ∈ movingOrbitReps hp.pos σ, r ∈ movingFinset σ ∧
        (SignedPerm.orbitFinset σ p r).card = p ∧
        SignedPerm.orbitFinset σ p r ⊆ movingFinset σ) ∧
        Set.PairwiseDisjoint (↑(movingOrbitReps hp.pos σ) : Set (Fin (t * p)))
          (SignedPerm.orbitFinset σ p))
      (e : Fin t ≃ ↥(movingOrbitReps hp.pos σ)),
      Function.Injective (fun ix : Fin t × Fin p => (σ ^ ix.2.1) (e ix.1).1) := by
    intro σ hσp hpart e ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ heq
    dsimp at heq
    have hm₁ : (σ ^ x₁.1) (e i₁).1 ∈ SignedPerm.orbitFinset σ p (e i₁).1 :=
      Finset.mem_image.mpr ⟨x₁.1, Finset.mem_range.mpr x₁.2, rfl⟩
    have hm₂ : (σ ^ x₂.1) (e i₂).1 ∈ SignedPerm.orbitFinset σ p (e i₂).1 :=
      Finset.mem_image.mpr ⟨x₂.1, Finset.mem_range.mpr x₂.2, rfl⟩
    have hi : i₁ = i₂ := by
      by_contra hne_i
      have hne_rep : (e i₁).1 ≠ (e i₂).1 :=
        fun h => hne_i (e.injective (Subtype.ext h))
      have hdisj : Disjoint (SignedPerm.orbitFinset σ p (e i₁).1)
          (SignedPerm.orbitFinset σ p (e i₂).1) :=
        hpart.2 (e i₁).2 (e i₂).2 hne_rep
      exact Finset.disjoint_left.mp hdisj hm₁ (heq ▸ hm₂)
    subst hi
    have hmov : σ (e i₁).1 ≠ (e i₁).1 :=
      (Finset.mem_filter.mp (hpart.1 (e i₁).1 (e i₁).2).1).2
    have hx_val := SignedPerm.prime_orbit_injective hp hσp hmov
      x₁.1 x₁.2 x₂.1 x₂.2 heq
    exact Prod.ext rfl (Fin.ext hx_val)
  let φR : Fin t × Fin p → Fin (t * p) := fun ix => (D.σR ^ ix.2.1) (eR ix.1).1
  let φC : Fin t × Fin p → Fin (t * p) := fun jx => (D.σC ^ jx.2.1) (eC jx.1).1
  have hinjR : Function.Injective φR := hinj_orb D.σR D.hσR_pow ⟨hpartR.1, hpartR.2.1⟩ eR
  have hinjC : Function.Injective φC := hinj_orb D.σC D.hσC_pow ⟨hpartC.1, hpartC.2.1⟩ eC
  let equivC : Fin t × Fin p ≃ Fin (t * p) :=
    Equiv.ofBijective φC ((Fintype.bijective_iff_injective_and_card φC).mpr ⟨hinjC, by simp⟩)
  have hinv_pow : ∀ (m : ℕ) (r c : Fin (t * p)),
      D.H ((D.σR ^ m) r) ((D.σC ^ m) c) = D.H r c := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro r c
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, D.hinv, ih]
  let B : Fin t → Fin t → Fin p → ℤ :=
    fun i j x => D.H (eR i).1 ((D.σC ^ x.1) (eC j).1)
  let A : Matrix (Fin t) (Fin t) ℤ := fun i j => ∑ x : Fin p, B i j x
  have hlift : IsBlockCirculantHadamardLift t p hp.pos A B := by
    refine ⟨fun i j x => D.hH.1 _ _, fun _ _ => rfl, ?_⟩
    intro i j d
    let r₁ : Fin (t * p) := φR (i, d)
    let r₂ : Fin (t * p) := φR (j, ⟨0, hp.pos⟩)
    have hr₂_eq : r₂ = (eR j).1 := by simp [r₂, φR]
    have hterm : ∀ (k : Fin t) (x : Fin p),
        B i k x * B j k ⟨(x.1 + d.1) % p, Nat.mod_lt _ hp.pos⟩ =
          D.H r₁ (equivC (k, cyclicAddEquiv hp.pos d x)) *
          D.H r₂ (equivC (k, cyclicAddEquiv hp.pos d x)) := by
      intro k x
      have hpow_c : (D.σC ^ ((x.1 + d.1) % p)) (eC k).1 =
          (D.σC ^ d.1) ((D.σC ^ x.1) (eC k).1) := by
        rw [perm_pow_mod D.hσC_pow (x.1 + d.1), Nat.add_comm, pow_add, Equiv.Perm.mul_apply]
      have h1 : B i k x = D.H r₁ (equivC (k, cyclicAddEquiv hp.pos d x)) := by
        dsimp [B, r₁, φR, equivC, φC, cyclicAddEquiv]
        rw [hpow_c, hinv_pow d.1]
      have h2 : B j k ⟨(x.1 + d.1) % p, Nat.mod_lt _ hp.pos⟩ =
          D.H r₂ (equivC (k, cyclicAddEquiv hp.pos d x)) := by
        dsimp [B, equivC, φC, cyclicAddEquiv]
        rw [hr₂_eq]
      rw [h1, h2]
    calc ∑ k : Fin t, ∑ x : Fin p,
          B i k x * B j k ⟨(x.1 + d.1) % p, Nat.mod_lt _ hp.pos⟩
        = ∑ k : Fin t, ∑ x : Fin p,
            D.H r₁ (equivC (k, cyclicAddEquiv hp.pos d x)) *
            D.H r₂ (equivC (k, cyclicAddEquiv hp.pos d x)) :=
          Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun x _ => hterm k x))
      _ = ∑ k : Fin t, ∑ y : Fin p, D.H r₁ (equivC (k, y)) * D.H r₂ (equivC (k, y)) := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          exact Equiv.sum_comp (cyclicAddEquiv hp.pos d)
            (fun y => D.H r₁ (equivC (k, y)) * D.H r₂ (equivC (k, y)))
      _ = ∑ ky : Fin t × Fin p, D.H r₁ (equivC ky) * D.H r₂ (equivC ky) :=
          (Fintype.sum_prod_type
            (fun ky : Fin t × Fin p => D.H r₁ (equivC ky) * D.H r₂ (equivC ky))).symm
      _ = ∑ c : Fin (t * p), D.H r₁ c * D.H r₂ c :=
          Equiv.sum_comp equivC (fun c => D.H r₁ c * D.H r₂ c)
      _ = (D.H * D.H.transpose) r₁ r₂ := by simp [Matrix.mul_apply, Matrix.transpose_apply]
      _ = if r₁ = r₂ then ((t * p : ℕ) : ℤ) else 0 := by
          rw [D.hH.2]
          simp [Matrix.one_apply]
      _ = if i = j ∧ d.1 = 0 then ((t * p : ℕ) : ℤ) else 0 := by
          have hr_iff : (r₁ = r₂) ↔ (i = j ∧ d.1 = 0) := by
            constructor
            · intro hr
              have hpair := hinjR hr
              exact ⟨(Prod.mk.inj hpair).1, congr_arg Fin.val (Prod.mk.inj hpair).2⟩
            · rintro ⟨rfl, hd0⟩
              have hd_eq : d = ⟨0, hp.pos⟩ := Fin.ext hd0
              dsimp only [r₁, r₂]
              rw [hd_eq]
          simp [hr_iff]
  exact ⟨A, B, isOddOrbitFrame_of_blockCirculantHadamardLift hp.pos hpOdd hlift, hlift⟩

private def flatOrbitEquiv {t p : ℕ} (hp : 0 < p) : Fin t × Fin p ≃ Fin (t * p) where
  toFun iu :=
    ⟨iu.1.1 * p + iu.2.1, by
      calc iu.1.1 * p + iu.2.1 < iu.1.1 * p + p := Nat.add_lt_add_left iu.2.2 _
        _ = (iu.1.1 + 1) * p := by rw [Nat.succ_mul]
        _ ≤ t * p := Nat.mul_le_mul_right p (Nat.succ_le_of_lt iu.1.2)⟩
  invFun idx :=
    (⟨idx.1 / p, Nat.div_lt_of_lt_mul (by simp [Nat.mul_comm])⟩,
     ⟨idx.1 % p, Nat.mod_lt _ hp⟩)
  left_inv iu := by
    rcases iu with ⟨i, u⟩
    apply Prod.ext
    · ext
      dsimp
      rw [Nat.mul_comm i.1 p, Nat.mul_add_div hp, Nat.div_eq_of_lt u.2, Nat.add_zero]
    · ext
      dsimp
      rw [Nat.mul_comm i.1 p, Nat.mul_add_mod, Nat.mod_eq_of_lt u.2]
  right_inv idx := by
    ext
    dsimp
    have h := Nat.div_add_mod idx.1 p
    rw [Nat.mul_comm] at h
    exact h

private lemma ofPerm_pow_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∀ m : ℕ, (SignedPerm.ofPerm σ) ^ m = SignedPerm.ofPerm (σ ^ m)
  | 0 => by ext <;> simp [SignedPerm.ofPerm]
  | m + 1 => by
    rw [pow_succ', pow_succ', ofPerm_pow_eq σ m]
    ext <;> simp [SignedPerm.ofPerm]

/-- **Backward Block-Circulant Realization**:
every `{±1}` block-circulant Hadamard lift `B` of block count `t ≥ 1` and block length `p ≥ 2`
explicitly constructs a Hadamard matrix `H` of order `t * p` together with a nontrivial signed
automorphism whose order divides `p`. For prime `p` its order is exactly `p`. -/
theorem exists_hadamard_with_prime_automorphism_of_blockCirculantLift {t p : ℕ}
    (hp2 : 2 ≤ p) (ht_pos : 1 ≤ t)
    {A : Matrix (Fin t) (Fin t) ℤ} {B : Fin t → Fin t → Fin p → ℤ}
    (hlift : IsBlockCirculantHadamardLift t p (by omega) A B) :
    ∃ (H : Matrix (Fin (t * p)) (Fin (t * p)) ℤ) (R C : SignedPerm (t * p)),
      IsHadamardMatrix (t * p) H ∧
      IsSignedAutomorphism H R C ∧
      R ^ p = 1 ∧ C ^ p = 1 ∧ (R ≠ 1 ∨ C ≠ 1) := by
  have hp : 0 < p := by omega
  let e := flatOrbitEquiv (t := t) hp
  let H : Matrix (Fin (t * p)) (Fin (t * p)) ℤ :=
    fun r c =>
      B (e.symm r).1 (e.symm c).1
        ⟨((e.symm c).2.1 + (e.symm r).2.1) % p, Nat.mod_lt _ hp⟩
  have hH : IsHadamardMatrix (t * p) H := by
    refine ⟨fun r c => hlift.1 _ _ _, ?_⟩
    ext r r'
    let i := (e.symm r).1
    let u := (e.symm r).2
    let j := (e.symm r').1
    let u' := (e.symm r').2
    let d : Fin p := ⟨(u'.1 + (p - u.1)) % p, Nat.mod_lt _ hp⟩
    have hshift : ∀ v : Fin p,
        (⟨((cyclicAddEquiv hp u v).1 + d.1) % p, Nat.mod_lt _ hp⟩ : Fin p) =
          ⟨(v.1 + u'.1) % p, Nat.mod_lt _ hp⟩ := by
      intro v
      ext
      dsimp [cyclicAddEquiv, d]
      rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
      have hadd : v.1 + u.1 + (u'.1 + (p - u.1)) = (v.1 + u'.1) + p := by
        have := u.2
        omega
      rw [hadd, Nat.add_mod_right]
    have hdot : (H * H.transpose) r r' =
        ∑ k : Fin t, ∑ x : Fin p,
          B i k x * B j k ⟨(x.1 + d.1) % p, Nat.mod_lt _ hp⟩ := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      calc ∑ v : Fin p, H r (e (k, v)) * H r' (e (k, v))
          = ∑ v : Fin p,
              B i k (cyclicAddEquiv hp u v) *
              B j k ⟨((cyclicAddEquiv hp u v).1 + d.1) % p, Nat.mod_lt _ hp⟩ := by
            refine Finset.sum_congr rfl (fun v _ => ?_)
            dsimp [H, i, u, j, u']
            simp only [Equiv.symm_apply_apply]
            rw [hshift v]
            rfl
        _ = ∑ x : Fin p, B i k x * B j k ⟨(x.1 + d.1) % p, Nat.mod_lt _ hp⟩ :=
            Equiv.sum_comp (cyclicAddEquiv hp u)
              (fun x : Fin p => B i k x * B j k ⟨(x.1 + d.1) % p, Nat.mod_lt _ hp⟩)
    rw [hdot, hlift.2.2 i j d]
    have hd_iff : (d.1 = 0) ↔ (u = u') := by
      dsimp only [d]
      constructor
      · intro hmod
        have hu_lt : u.1 < p := u.2
        have hu'_lt : u'.1 < p := u'.2
        have hsum_pos : 0 < u'.1 + (p - u.1) := by omega
        have hsum_lt : u'.1 + (p - u.1) < p * 2 := by omega
        rcases Nat.dvd_of_mod_eq_zero hmod with ⟨q, hq⟩
        have hne0 : q ≠ 0 := by
          intro hq0
          rw [hq0, Nat.mul_zero] at hq
          omega
        have hlt2 : q < 2 := by
          by_contra hge2
          have hle : p * 2 ≤ p * q := Nat.mul_le_mul_left p (Nat.le_of_not_lt hge2)
          rw [← hq] at hle
          omega
        have hq1 : q = 1 := by omega
        rw [hq1, Nat.mul_one] at hq
        exact Fin.ext (by omega)
      · intro heq
        rw [heq]
        have hadd : u'.1 + (p - u'.1) = p := by
          have : u'.1 < p := u'.2
          omega
        rw [hadd, Nat.mod_self]
    have hrr'_iff : (i = j ∧ d.1 = 0) ↔ (r = r') := by
      rw [hd_iff]
      constructor
      · rintro ⟨hij, huu'⟩
        have hpair : e.symm r = e.symm r' := Prod.ext hij huu'
        exact e.symm.injective hpair
      · intro hrr'
        dsimp only [i, j, u, u']
        rw [hrr']
        exact ⟨rfl, rfl⟩
    simp [Matrix.one_apply, hrr'_iff]
  let oneMod : Fin p := ⟨1, hp2⟩
  let τ : Equiv.Perm (Fin t × Fin p) := (Equiv.refl (Fin t)).prodCongr (cyclicAddEquiv hp oneMod)
  let σR : Equiv.Perm (Fin (t * p)) := (e.symm.trans τ).trans e
  let σC : Equiv.Perm (Fin (t * p)) := σR.symm
  have hτ_pow : ∀ m : ℕ, ∀ iu : Fin t × Fin p,
      (τ ^ m) iu = (iu.1, ⟨(iu.2.1 + m) % p, Nat.mod_lt _ hp⟩) := by
    intro m
    induction m with
    | zero =>
      intro ⟨i, u⟩
      simp [Nat.mod_eq_of_lt u.2]
    | succ m ih =>
      intro ⟨i, u⟩
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      refine Prod.ext rfl (Fin.ext ?_)
      simp only [τ, Equiv.prodCongr_apply, Prod.map_snd, cyclicAddEquiv, oneMod, Equiv.coe_fn_mk]
      rw [Nat.mod_add_mod, Nat.add_assoc]
  have hσR_pow_m : ∀ m : ℕ, ∀ r : Fin (t * p), (σR ^ m) r = e ((τ ^ m) (e.symm r)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro r
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      simp only [σR, Equiv.trans_apply, Equiv.symm_apply_apply, pow_succ', Equiv.Perm.mul_apply]
  have hσR_p : σR ^ p = 1 := by
    ext r
    rw [hσR_pow_m p r, hτ_pow p (e.symm r)]
    have hmod : ((e.symm r).2.1 + p) % p = (e.symm r).2.1 := by
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (e.symm r).2.2]
    have hpair : ((e.symm r).1, (⟨((e.symm r).2.1 + p) % p, Nat.mod_lt _ hp⟩ : Fin p)) =
        e.symm r :=
      Prod.ext rfl (Fin.ext hmod)
    rw [hpair, Equiv.apply_symm_apply, Equiv.Perm.one_apply]
  have hσC_p : σC ^ p = 1 := by
    change (σR⁻¹) ^ p = 1
    rw [inv_pow, hσR_p, inv_one]
  have hinv_H : ∀ r c : Fin (t * p), H (σR r) (σC c) = H r c := by
    intro r c
    have hR_symm : e.symm (σR r) = τ (e.symm r) := by
      simp [σR]
    have hC_symm : e.symm (σC c) = τ.symm (e.symm c) := by
      simp [σC, σR]
    have hτ_fst : (τ (e.symm r)).1 = (e.symm r).1 := by
      simp [τ]
    have hτ_snd : (τ (e.symm r)).2.1 = ((e.symm r).2.1 + 1) % p := by
      simp [τ, cyclicAddEquiv, oneMod]
    have hτs_fst : (τ.symm (e.symm c)).1 = (e.symm c).1 := by
      simp [τ, Equiv.prodCongr_symm]
    have hτs_snd : (τ.symm (e.symm c)).2.1 = ((e.symm c).2.1 + (p - 1)) % p := by
      simp [τ, Equiv.prodCongr_symm, cyclicAddEquiv, oneMod]
    dsimp only [H]
    rw [hR_symm, hC_symm, hτ_fst, hτ_snd, hτs_fst, hτs_snd]
    congr 1
    apply Fin.ext
    dsimp only
    rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
    have hadd : (e.symm c).2.1 + (p - 1) + ((e.symm r).2.1 + 1) =
        ((e.symm c).2.1 + (e.symm r).2.1) + p := by omega
    rw [hadd, Nat.add_mod_right]
  let R : SignedPerm (t * p) := SignedPerm.ofPerm σR
  let C : SignedPerm (t * p) := SignedPerm.ofPerm σC
  have haut : IsSignedAutomorphism H R C := by
    ext i j
    have hL : (R.toMatrix * H) i j = H (σR.symm i) j := by
      simp only [R, SignedPerm.toMatrix, SignedPerm.ofPerm, Matrix.mul_apply]
      rw [Finset.sum_eq_single (σR.symm i)]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hR_mat : (H * C.toMatrix) i j = H i (σC j) := by
      simp only [C, SignedPerm.toMatrix, SignedPerm.ofPerm, Matrix.mul_apply]
      rw [Finset.sum_eq_single (σC j)]
      · simp
      · intro k _ hk
        have hk' : j ≠ σC.symm k := fun h => hk (by rw [h, Equiv.apply_symm_apply])
        simp [hk']
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hL, hR_mat]
    have := hinv_H (σR.symm i) j
    simpa using this.symm
  have hRp : R ^ p = 1 := by
    dsimp [R]
    rw [ofPerm_pow_eq, hσR_p, SignedPerm.ofPerm_one]
  have hCp : C ^ p = 1 := by
    dsimp [C]
    rw [ofPerm_pow_eq, hσC_p, SignedPerm.ofPerm_one]
  have hR_ne : R ≠ 1 := by
    intro hR1
    have hperm1 : σR = 1 := congr_arg SignedPerm.perm hR1
    let r₀ := e (⟨0, ht_pos⟩, ⟨0, hp⟩)
    have happ : σR r₀ = r₀ := by
      simpa using congr_fun (congr_arg DFunLike.coe hperm1) r₀
    have hsymm := congr_arg e.symm happ
    have hLHS : e.symm (σR r₀) = (⟨0, ht_pos⟩, ⟨1 % p, Nat.mod_lt _ hp⟩) := by
      simp [σR, r₀, τ, cyclicAddEquiv, oneMod]
    have hRHS : e.symm r₀ = (⟨0, ht_pos⟩, ⟨0, hp⟩) := by
      simp [r₀]
    rw [hLHS, hRHS] at hsymm
    have hval : 1 % p = 0 := congr_arg Fin.val (Prod.mk.inj hsymm).2
    rw [Nat.mod_eq_of_lt hp2] at hval
    omega
  exact ⟨H, R, C, hH, haut, hRp, hCp, Or.inl hR_ne⟩

/-- **Exact Block-Circulant Lift Characterization at Order `2676 = 12 × 223`**:
an order-`2676` Hadamard matrix admitting a nontrivial order-`223` signed automorphism exists if
and only if some `12 × 12` all-odd orbit frame `A` (`A * Aᵀ = 2676 • I₁₂`) lifts to a compatible
`12 × 12` length-`223` `{±1}` block-circulant Hadamard family `B`. -/
theorem order2676_prime223_automorphism_iff_orbitLift :
    (∃ (H : Matrix (Fin 2676) (Fin 2676) ℤ) (R C : SignedPerm 2676),
      IsHadamardMatrix 2676 H ∧ IsSignedAutomorphism H R C ∧
      R ^ 223 = 1 ∧ C ^ 223 = 1 ∧ (R ≠ 1 ∨ C ≠ 1)) ↔
    (∃ (A : Matrix (Fin 12) (Fin 12) ℤ) (B : Fin 12 → Fin 12 → Fin 223 → ℤ),
      IsOddOrbitFrame 12 223 A ∧ IsBlockCirculantHadamardLift 12 223 (by decide) A B) := by
  constructor
  · rintro ⟨H, R, C, hH, haut, hRp, hCp, hne⟩
    have hp223 : Nat.Prime 223 := by norm_num
    have hodd223 : Odd 223 := ⟨111, by norm_num⟩
    exact @exists_blockCirculantHadamardLift_of_prime_automorphism 12 223
      hp223 hodd223 (by decide) (by decide) H hH R C haut hRp hCp hne
  · rintro ⟨A, B, _, hlift⟩
    exact @exists_hadamard_with_prime_automorphism_of_blockCirculantLift 12 223
      (by decide) (by decide) A B hlift

/-- Explicit witness theorem for `OddOrbitFrameOrder2676Exists` via
`paleyQuaternionOrbitFrame2676 = diag(Q, Q, Q) * H₁₂`. -/
theorem exists_oddOrbitFrameOrder2676 :
    ∃ A : Matrix (Fin 12) (Fin 12) ℤ,
      (∀ i j : Fin 12, Odd (A i j)) ∧
      A * A.transpose = (2676 : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ) := by
  refine ⟨paleyQuaternionOrbitFrame2676, paleyQuaternionOrbitFrame2676_isOddOrbitFrame.1, ?_⟩
  have h2676 : (((12 * 223 : ℕ) : ℤ)) = (2676 : ℤ) := by norm_num
  simpa [h2676] using paleyQuaternionOrbitFrame2676_isOddOrbitFrame.2

end TruthMines.HadamardOpenOrders
