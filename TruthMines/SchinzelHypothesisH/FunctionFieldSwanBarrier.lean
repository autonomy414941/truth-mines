import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Function-Field Swan–Stickelberger Barrier: Unconditional Failure of Naive Hypothesis H in `𝔽₃[t][X]`

Over the polynomial ring `R = 𝔽_q[t]` — the closest global-ring analogue of `ℤ` — the naive
translation of Bunyakovsky's Conjecture and Schinzel's Hypothesis H asserts that every irreducible
polynomial `F(X) ∈ R[X]` of degree `≥ 1` with no fixed prime divisor in `R` takes irreducible
values `F(u) ∈ R` for infinitely many `u ∈ R`.

Swan (*Pacific J. Math.* **12** (1962), 1099–1106) and Conrad, Conrad, and Gross (*J. Number Theory*
**129** (2009), 1379–1407) discovered that **naive Hypothesis H is false in `𝔽_q[t][X]`** due to
Stickelberger–Swan parity obstructions arising from inseparable `p`-th power derivatives.

This module gives a self-contained, pure-kernel Lean 4 proof of this barrier over `𝔽₃[t]` using the
explicit degree-`12` polynomial

  `swanPoly = X¹² + (t⁴ + t³) ∈ (𝔽₃[t])[X]`:

1. `swanPoly_monic` & `swanPoly_natDegree`: `swanPoly` is monic of degree `12`.
2. `swanPoly_irreducible`: `swanPoly` is **irreducible** in `(𝔽₃[t])[X]` (by Eisenstein's criterion
   at the prime `t + 1 ∈ 𝔽₃[t]`).
3. `swanPoly_noFixedNonUnitDivisor`: `swanPoly.eval 1 - swanPoly.eval 0 = 1`, so **no non-unit**
   (in particular, no prime/irreducible polynomial `π ∈ 𝔽₃[t]`) divides `swanPoly.eval u` for all
   `u ∈ 𝔽₃[t]` — Schinzel's Condition `(S)` holds with coprime adjacent evaluations.
4. `not_irreducible_swanPoly_eval`: **For every polynomial `u ∈ 𝔽₃[t]`, `swanPoly.eval u` is
   reducible in `𝔽₃[t]`** (`¬ Irreducible (swanPoly.eval u)` — zero irreducible values, not even
   one!), proved via Frobenius `N`-cycle Vandermonde sign parity (`δ² = -1` vs. `δ² = +1`) on
   `AdjoinRoot (swanPoly.eval u)`.
5. `naiveFunctionFieldHypothesisH_false`: refutes naive Bunyakovsky / Schinzel Hypothesis H over
   `𝔽₃[t]`, certifying that any valid proof of Hypothesis H over `ℤ` must exploit structure beyond
   UFD/Dedekind axioms + Condition `(S)` that excludes inseparable `p`-th power derivatives.
-/

set_option autoImplicit false

namespace TruthMines.SchinzelHypothesisH

open Polynomial

noncomputable section

/-- Base polynomial ring `𝔽₃[t] = (ZMod 3)[X]`. -/
abbrev F3Poly : Type := (ZMod 3)[X]

/-- The indeterminate `t ∈ 𝔽₃[t]`. -/
def tVar : F3Poly := Polynomial.X

/-- **Swan-Type Counterexample Polynomial `F(X) = X¹² + (t⁴ + t³) ∈ (𝔽₃[t])[X]`**. -/
def swanPoly : Polynomial F3Poly :=
  Polynomial.X ^ 12 + Polynomial.C (tVar ^ 4 + tVar ^ 3)

theorem swanPoly_monic : swanPoly.Monic := by
  unfold swanPoly
  exact Polynomial.monic_X_pow_add_C (tVar ^ 4 + tVar ^ 3) (by decide : 12 ≠ 0)

theorem swanPoly_natDegree : swanPoly.natDegree = 12 := by
  unfold swanPoly
  exact Polynomial.natDegree_X_pow_add_C (n := 12) (r := tVar ^ 4 + tVar ^ 3)

theorem swanPoly_eval (u : F3Poly) :
    swanPoly.eval u = u ^ 12 + (tVar ^ 4 + tVar ^ 3) := by
  simp [swanPoly]

/-- Exact unit difference `F(1) - F(0) = 1` in `𝔽₃[t]`. -/
theorem swanPoly_eval_one_sub_eval_zero :
    swanPoly.eval 1 - swanPoly.eval 0 = 1 := by
  rw [swanPoly_eval, swanPoly_eval]
  ring

/-- **Condition `(S)` (No Fixed Non-Unit / Prime Divisor in `𝔽₃[t]`)**:
For every non-unit `π ∈ 𝔽₃[t]`, there exists `u ∈ 𝔽₃[t]` such that `¬ (π ∣ swanPoly.eval u)`. -/
theorem swanPoly_noFixedNonUnitDivisor :
    ∀ π : F3Poly, ¬ IsUnit π → ∃ u : F3Poly, ¬ (π ∣ swanPoly.eval u) := by
  intro π hnu
  by_contra hall
  push Not at hall
  have h1 : π ∣ swanPoly.eval 1 - swanPoly.eval 0 := dvd_sub (hall 1) (hall 0)
  rw [swanPoly_eval_one_sub_eval_zero] at h1
  exact hnu (isUnit_of_dvd_one h1)

/-! ## Eisenstein Irreducibility of `swanPoly` in `(𝔽₃[t])[X]` -/

/-- **`swanPoly = X¹² + t³(t + 1)` is Irreducible in `(𝔽₃[t])[X]`**:
Proved via Eisenstein's criterion at the degree-`1` prime `t + 1 ∈ 𝔽₃[t]`. -/
theorem swanPoly_irreducible : Irreducible swanPoly := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let pLin : F3Poly := tVar + 1
  have hp_deg : pLin.degree = 1 := by
    dsimp [pLin, tVar]
    simpa using Polynomial.degree_X_add_C (1 : ZMod 3)
  have hp_irr : Irreducible pLin := Polynomial.irreducible_of_degree_eq_one hp_deg
  have hp_prime : Prime pLin := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
  have hp_ne : pLin ≠ 0 := hp_prime.ne_zero
  let P : Ideal F3Poly := Ideal.span ({pLin} : Set F3Poly)
  have hP_prime : P.IsPrime := (Ideal.span_singleton_prime hp_ne).mpr hp_prime
  have hdeg_swan : swanPoly.degree = 12 := by
    unfold swanPoly
    exact Polynomial.degree_X_pow_add_C (by decide : 0 < 12) (tVar ^ 4 + tVar ^ 3)
  refine Polynomial.irreducible_of_eisenstein_criterion (P := P) hP_prime
    ?_ ?_ ?_ ?_ swanPoly_monic.isPrimitive
  · rw [swanPoly_monic.leadingCoeff]
    dsimp [P]
    rw [Ideal.mem_span_singleton]
    exact hp_prime.not_dvd_one
  · intro k hk
    rw [hdeg_swan] at hk
    have hk_lt : k < 12 := WithBot.coe_lt_coe.mp hk
    dsimp [P]
    rw [Ideal.mem_span_singleton]
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have hc0 : swanPoly.coeff 0 = pLin * tVar ^ 3 := by
        unfold swanPoly
        simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, OfNat.zero_ne_ofNat, ↓reduceIte,
          Polynomial.coeff_C_zero, zero_add]
        dsimp [pLin]; ring
      rw [hc0]
      exact dvd_mul_right pLin (tVar ^ 3)
    · have hck : swanPoly.coeff k = 0 := by
        unfold swanPoly
        rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C]
        split_ifs <;> first | omega | simp
      rw [hck]
      exact dvd_zero pLin
  · rw [hdeg_swan]; decide
  · dsimp [P]
    rw [sq, Ideal.span_singleton_mul_span_singleton, Ideal.mem_span_singleton]
    have hc0 : swanPoly.coeff 0 = pLin * tVar ^ 3 := by
      unfold swanPoly
      simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, OfNat.zero_ne_ofNat, ↓reduceIte,
        Polynomial.coeff_C_zero, zero_add]
      dsimp [pLin]; ring
    rw [hc0]
    rintro ⟨q, hq⟩
    have hmul : pLin * tVar ^ 3 = pLin * (pLin * q) := by
      calc pLin * tVar ^ 3 = (pLin * pLin) * q := hq
        _ = pLin * (pLin * q) := mul_assoc _ _ _
    have hcancel : tVar ^ 3 = pLin * q := mul_left_cancel₀ hp_ne hmul
    have hev := congr_arg (Polynomial.eval (-1 : ZMod 3)) hcancel
    dsimp [pLin, tVar] at hev
    simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_one] at hev
    have hbad : ((-1 : ZMod 3) ^ 3) = ((-1 : ZMod 3) + 1) * q.eval (-1) := hev
    have h0 : ((-1 : ZMod 3) + 1) = 0 := neg_add_cancel (1 : ZMod 3)
    have hneg1 : (-1 : ZMod 3) ^ 3 = -1 := by ring
    rw [h0, zero_mul, hneg1] at hbad
    exact one_ne_zero (neg_eq_zero.mp hbad)

/-! ## Frobenius–Vandermonde Parity Obstruction on `AdjoinRoot g` over `𝔽₃` -/

private theorem zmod3_pow_twelve_of_ne_zero {c : ZMod 3} (hc : c ≠ 0) : c ^ 12 = 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h2 : c ^ 2 = 1 := ZMod.pow_card_sub_one_eq_one hc
  calc c ^ 12 = (c ^ 2) ^ 6 := by ring
    _ = 1 ^ 6 := by rw [h2]
    _ = 1 := one_pow 6

private theorem zmod3_pow_three (c : ZMod 3) : c ^ 3 = c := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact ZMod.pow_card c

private theorem even_upper_triangle_card_mul_four (m : ℕ) :
    Even (((Finset.range (4 * m)) ×ˢ (Finset.range (4 * m))).filter
      (fun p : ℕ × ℕ => p.1 < p.2)).card := by
  let tri (n : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.range n) ×ˢ (Finset.range n)).filter (fun p : ℕ × ℕ => p.1 < p.2)
  have hstep : ∀ n : ℕ, (tri (n + 1)).card = (tri n).card + n := by
    intro n
    have hdisj : Disjoint (tri n) ((Finset.range n).image (fun i => (i, n))) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [Finset.mem_image] at hp2
      rcases hp2 with ⟨i, _, rfl⟩
      dsimp [tri] at hp1
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp1
      omega
    have hunion : tri (n + 1) = tri n ∪ (Finset.range n).image (fun i => (i, n)) := by
      ext ⟨a, b⟩
      simp only [tri, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_union,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, hb⟩, hab⟩
        by_cases hbn : b = n
        · subst hbn
          exact Or.inr ⟨a, hab, rfl, rfl⟩
        · exact Or.inl ⟨⟨by omega, by omega⟩, hab⟩
      · rintro (⟨⟨ha, hb⟩, hab⟩ | ⟨i, hi, rfl, rfl⟩)
        · exact ⟨⟨by omega, by omega⟩, hab⟩
        · exact ⟨⟨by omega, by omega⟩, hi⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_range]
  change Even (tri (4 * m)).card
  induction m with
  | zero =>
    have : (tri 0).card = 0 := by simp [tri]
    rw [Nat.mul_zero, this]
    exact ⟨0, rfl⟩
  | succ k ih =>
    have h4 : 4 * (k + 1) = 4 * k + 1 + 1 + 1 + 1 := by omega
    rw [h4, hstep, hstep, hstep, hstep]
    rcases ih with ⟨r, hr⟩
    refine ⟨r + (8 * k + 3), ?_⟩
    omega

/-- **Stickelberger–Swan Frobenius Parity Theorem for `g' = t³` and `4 ∣ deg(g)` over `𝔽₃`**:
No monic polynomial `g ∈ 𝔽₃[t]` of positive multiple-of-`4` degree `4 m` (`m ≥ 1`) with constant
term `g(0) = 1` and formal derivative `g'(t) = t³` can be irreducible in `𝔽₃[t]`. -/
theorem not_irreducible_of_monic_deg_mul_four_deriv_X_cube {g : F3Poly} {m : ℕ}
    (hm : 1 ≤ m) (hg_mon : g.Monic) (hg_deg : g.natDegree = 4 * m)
    (hg_const : g.coeff 0 = 1) (hg_deriv : g.derivative = tVar ^ 3) :
    ¬ Irreducible g := by
  intro hg_irr
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Irreducible g) := ⟨hg_irr⟩
  let N : ℕ := 4 * m
  have hN_eq : g.natDegree = N := hg_deg
  have hN_ge4 : 4 ≤ N := by dsimp [N]; omega
  let E := AdjoinRoot g
  let pb := AdjoinRoot.powerBasis hg_mon.ne_zero
  let finEquiv : E ≃ (Fin g.natDegree → ZMod 3) := pb.basis.equivFun.toEquiv
  let _ : Fintype E := Fintype.ofEquiv (Fin g.natDegree → ZMod 3) finEquiv.symm
  have hcard_E : Fintype.card E = 3 ^ N := by
    rw [Fintype.card_congr finEquiv, Fintype.card_fun, ZMod.card 3, Fintype.card_fin, hN_eq]
  let j : ZMod 3 →+* E := algebraMap (ZMod 3) E
  have hchar3 : (3 : E) = 0 := by
    have h30 : (3 : ZMod 3) = 0 := ZMod.natCast_self 3
    have hmap : j (3 : ZMod 3) = j 0 := congr_arg j h30
    simpa only [map_ofNat, map_zero] using hmap
  have htwo_ne : (2 : E) ≠ 0 := by
    intro h20
    have h10 : (1 : E) = 0 := by
      calc (1 : E) = (3 : E) - (2 : E) := by norm_num
        _ = 0 - 0 := by rw [hchar3, h20]
        _ = 0 := sub_zero 0
    exact one_ne_zero h10
  have hadd_cube : ∀ x y : E, (x + y) ^ 3 = x ^ 3 + y ^ 3 := by
    intro x y
    calc (x + y) ^ 3 = x ^ 3 + y ^ 3 + (3 : E) * (x ^ 2 * y + x * y ^ 2) := by ring
      _ = x ^ 3 + y ^ 3 := by rw [hchar3, zero_mul, add_zero]
  let frob : E →+* E :=
    { toFun := fun x => x ^ 3
      map_one' := one_pow 3
      map_mul' := fun x y => mul_pow x y 3
      map_zero' := zero_pow (by decide)
      map_add' := hadd_cube }
  have hfrob_j : ∀ c : ZMod 3, frob (j c) = j c := by
    intro c
    change (j c) ^ 3 = j c
    rw [← map_pow, zmod3_pow_three]
  have heval_frob : ∀ (P : F3Poly) (x : E), (P.map j).eval (x ^ 3) = ((P.map j).eval x) ^ 3 := by
    intro P x
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [Polynomial.map_add, Polynomial.eval_add, hp, hq, hadd_cube]
    | monomial k c =>
      simp only [Polynomial.map_monomial, Polynomial.eval_monomial]
      change j c * (x ^ 3) ^ k = frob (j c * x ^ k)
      rw [map_mul, hfrob_j, map_pow]
      rfl
  have heval_frob_iter : ∀ (d : ℕ) (P : F3Poly) (x : E),
      (P.map j).eval (x ^ (3 ^ d)) = ((P.map j).eval x) ^ (3 ^ d) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      intro P x
      have hpow : x ^ (3 ^ (d + 1)) = (x ^ (3 ^ d)) ^ 3 := by
        rw [pow_succ, pow_mul]
      rw [hpow, heval_frob, ih, ← pow_mul, ← pow_succ]
  let α : E := AdjoinRoot.root g
  let r : ℕ → E := fun k => α ^ (3 ^ k)
  have hr_step : ∀ k : ℕ, r (k + 1) = (r k) ^ 3 := by
    intro k
    dsimp [r]
    rw [pow_succ, pow_mul]
  have hr_root0 : (g.map j).eval (r 0) = 0 := by
    dsimp [r, α]
    rw [pow_one, Polynomial.eval_map]
    exact AdjoinRoot.eval₂_root g
  have hr_root : ∀ k : ℕ, (g.map j).eval (r k) = 0 := by
    intro k
    induction k with
    | zero => exact hr_root0
    | succ k ih => rw [hr_step, heval_frob, ih, zero_pow (by decide)]
  have hr_N : r N = r 0 := by
    dsimp [r]
    rw [pow_one, ← hcard_E]
    exact FiniteField.pow_card α
  -- Pairwise distinctness of `r 0, …, r (N - 1)`.
  have hr_inj : ∀ i < N, ∀ k < N, r i = r k → i = k := by
    have hlt_false : ∀ i k : ℕ, i < k → k < N → r i ≠ r k := by
      intro i k hik hkN heq
      have hshift : ∀ s : ℕ, r (i + s) = r (k + s) := by
        intro s
        induction s with
        | zero => simpa using heq
        | succ s ih =>
          rw [← add_assoc, ← add_assoc, hr_step, hr_step, ih]
      let d : ℕ := k - i
      have hd_pos : 0 < d := by omega
      have hd_lt : d < N := by omega
      have h1 := hshift (N - i)
      have hiN : i + (N - i) = N := by omega
      have hkN_eq : k + (N - i) = N + d := by omega
      rw [hiN, hkN_eq, hr_N] at h1
      have hrNd : r (N + d) = r d := by
        dsimp [r]
        rw [pow_add, pow_mul]
        have hαN : α ^ (3 ^ N) = α := by rw [← hcard_E]; exact FiniteField.pow_card α
        rw [hαN]
      rw [hrNd] at h1
      -- `h1 : r 0 = r d`, so `α = α ^ (3 ^ d)` and every `z : E` satisfies `z ^ (3 ^ d) = z`!
      have hr0_eq : r 0 = α := by dsimp [r]; rw [pow_one]
      have h1' : α = α ^ (3 ^ d) := hr0_eq.symm.trans h1
      have hall_fix : ∀ z : E, z ^ (3 ^ d) = z := by
        intro z
        induction z using AdjoinRoot.induction_on with
        | ih P =>
          have hmk' : AdjoinRoot.mk g P = (P.map j).eval α := by
            let φ₁ : F3Poly →+* E := AdjoinRoot.mk g
            let φ₂ : F3Poly →+* E := (Polynomial.evalRingHom α).comp (Polynomial.mapRingHom j)
            change φ₁ P = φ₂ P
            have hC_eq : ∀ c : ZMod 3, φ₁ (Polynomial.C c) = φ₂ (Polynomial.C c) := by
              intro c
              have hc_nat : Polynomial.C c = ((c.val : ℕ) : F3Poly) := by
                rw [← Polynomial.C_eq_natCast, ZMod.natCast_zmod_val]
              rw [hc_nat, map_natCast, map_natCast]
            have hX_eq : φ₁ Polynomial.X = φ₂ Polynomial.X := by
              change AdjoinRoot.root g = (Polynomial.X.map j).eval α
              simp [α]
            induction P using Polynomial.induction_on with
            | C c => exact hC_eq c
            | add p q hp hq => simp only [map_add, hp, hq]
            | monomial n c _ =>
              simp only [map_mul, map_pow, hC_eq, hX_eq]
          rw [hmk', ← heval_frob_iter, ← h1']
      let Q : E[X] := X ^ (3 ^ d) - X
      have h3d_gt1 : 1 < 3 ^ d := Nat.one_lt_pow hd_pos.ne' (by decide)
      have hQ_ne : Q ≠ 0 := by
        intro h0
        have hc := congr_arg (fun p : E[X] => p.coeff (3 ^ d)) h0
        have hne1 : (1 : ℕ) ≠ 3 ^ d := h3d_gt1.ne
        simp [Q, Polynomial.coeff_X_pow, Polynomial.coeff_X, hne1] at hc
      have hQ_deg : Q.natDegree ≤ 3 ^ d := by
        dsimp [Q]
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · simp
        · rw [Polynomial.natDegree_X]; omega
      have huniv_sub : (Finset.univ : Finset E) ⊆ Q.roots.toFinset := by
        intro z _
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def]
        simp [Q, hall_fix z]
      have hcard_le : 3 ^ N ≤ 3 ^ d := by
        calc 3 ^ N = Fintype.card E := hcard_E.symm
          _ = (Finset.univ : Finset E).card := rfl
          _ ≤ Q.roots.toFinset.card := Finset.card_le_card huniv_sub
          _ ≤ Q.roots.card := Multiset.toFinset_card_le _
          _ ≤ Q.natDegree := Polynomial.card_roots' Q
          _ ≤ 3 ^ d := hQ_deg
      have hN_le_d : N ≤ d := (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp hcard_le
      omega
    intro i hi k hk heq
    rcases lt_trichotomy i k with hlt | rfl | hgt
    · exact (hlt_false i k hlt hk heq).elim
    · rfl
    · exact (hlt_false k i hgt hi heq.symm).elim
  -- Complete linear factorization `g.map j = ∏ k ∈ Finset.range N, (X - C (r k))`.
  have hsplit : g.map j = ∏ k ∈ Finset.range N, (X - C (r k)) := by
    have hdvd_sub : ∀ m_len ≤ N, (∏ k ∈ Finset.range m_len, (X - C (r k))) ∣ g.map j := by
      intro m_len
      induction m_len with
      | zero => intro _; simp
      | succ s ih =>
        intro hsN
        rcases ih (by omega) with ⟨q_s, hq_s⟩
        have hs_root : q_s.eval (r s) = 0 := by
          have hev := congr_arg (Polynomial.eval (r s)) hq_s
          rw [hr_root s, Polynomial.eval_mul, Polynomial.eval_prod] at hev
          have hprod_ne : (∏ k ∈ Finset.range s, (X - C (r k)).eval (r s)) ≠ 0 := by
            rw [Finset.prod_ne_zero_iff]
            intro k hk
            rw [Finset.mem_range] at hk
            simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
            exact fun heq => (Nat.ne_of_lt hk) (hr_inj s hsN k (lt_trans hk hsN) heq).symm
          exact (mul_eq_zero.mp hev.symm).resolve_left hprod_ne
        rcases Polynomial.dvd_iff_isRoot.mpr hs_root with ⟨q_next, hq_next⟩
        refine ⟨q_next, ?_⟩
        rw [Finset.prod_range_succ, hq_s, hq_next, mul_assoc]
    rcases hdvd_sub N le_rfl with ⟨q, hq⟩
    have hg_map_mon : (g.map j).Monic := hg_mon.map j
    have hg_map_deg : (g.map j).natDegree = N := by
      rw [hg_mon.natDegree_map j, hN_eq]
    let P_lin : E[X] := ∏ k ∈ Finset.range N, (X - C (r k))
    have hP_mon : P_lin.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C (r k)
    have hP_deg : P_lin.natDegree = N := by
      dsimp [P_lin]
      rw [Polynomial.natDegree_prod _ _ fun k _ => (Polynomial.monic_X_sub_C (r k)).ne_zero]
      simp
    have hq_ne : q ≠ 0 := fun h0 => hg_map_mon.ne_zero (by rw [hq, h0, mul_zero])
    have hq_deg : q.natDegree = 0 := by
      have := Polynomial.natDegree_mul hP_mon.ne_zero hq_ne
      change (P_lin * q).natDegree = P_lin.natDegree + q.natDegree at this
      rw [← hq, hg_map_deg, hP_deg] at this
      omega
    have hq_lc : q.leadingCoeff = 1 := by
      have := Polynomial.leadingCoeff_mul P_lin q
      change (P_lin * q).leadingCoeff = P_lin.leadingCoeff * q.leadingCoeff at this
      rw [← hq, hg_map_mon.leadingCoeff, hP_mon.leadingCoeff, one_mul] at this
      exact this.symm
    have hq_eq1 : q = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg]
      rw [Polynomial.leadingCoeff, hq_deg] at hq_lc
      rw [hq_lc, map_one]
    rw [hq, hq_eq1, mul_one]
  -- Vandermonde product `δ` over `0 ≤ i < k < N`.
  let pairs : Finset (ℕ × ℕ) :=
    ((Finset.range N) ×ˢ (Finset.range N)).filter (fun p => p.1 < p.2)
  let δ : E := ∏ p ∈ pairs, (r p.2 - r p.1)
  have hδ_ne : δ ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
    simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    rw [sub_ne_zero]
    exact fun heq => (Nat.ne_of_lt hp.2) (hr_inj p.2 hp.1.2 p.1 hp.1.1 heq).symm
  -- Computation A: `δ ^ 3 = -δ`, hence `δ ^ 2 = -1`.
  have hδ_sq_neg : δ ^ 2 = -1 := by
    have hfrob_δ : δ ^ 3 = ∏ p ∈ pairs, (r (p.2 + 1) - r (p.1 + 1)) := by
      change frob δ = _
      dsimp [δ]
      rw [map_prod]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [map_sub]
      change (r p.2) ^ 3 - (r p.1) ^ 3 = _
      rw [← hr_step, ← hr_step]
    let pairsHi : Finset (ℕ × ℕ) := pairs.filter (fun p => p.2 = N - 1)
    let pairsLo : Finset (ℕ × ℕ) := pairs.filter (fun p => p.2 ≠ N - 1)
    let pairsZero : Finset (ℕ × ℕ) := pairs.filter (fun p => p.1 = 0)
    let pairsPos : Finset (ℕ × ℕ) := pairs.filter (fun p => p.1 ≠ 0)
    have hsplit_frob :
        (∏ p ∈ pairs, (r (p.2 + 1) - r (p.1 + 1))) =
          (∏ p ∈ pairsHi, (r (p.2 + 1) - r (p.1 + 1))) *
            (∏ p ∈ pairsLo, (r (p.2 + 1) - r (p.1 + 1))) :=
      (Finset.prod_filter_mul_prod_filter_not pairs (fun p => p.2 = N - 1) _).symm
    have hsplit_orig :
        δ = (∏ p ∈ pairsZero, (r p.2 - r p.1)) * (∏ p ∈ pairsPos, (r p.2 - r p.1)) :=
      (Finset.prod_filter_mul_prod_filter_not pairs (fun p => p.1 = 0) _).symm
    have hlo_eq :
        (∏ p ∈ pairsLo, (r (p.2 + 1) - r (p.1 + 1))) =
          ∏ q ∈ pairsPos, (r q.2 - r q.1) := by
      refine Finset.prod_nbij (fun p => (p.1 + 1, p.2 + 1)) ?_ ?_ ?_ ?_
      · intro ⟨a, b⟩ hp
        simp only [pairsLo, pairs, pairsPos, Finset.mem_filter, Finset.mem_product,
          Finset.mem_range] at hp ⊢
        exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
      · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
        simp only [Prod.mk.injEq] at heq
        ext <;> dsimp <;> omega
      · intro ⟨a, b⟩ hq
        simp only [pairsPos, pairs, pairsLo, Finset.mem_filter, Finset.mem_product,
          Finset.mem_range, Set.mem_image, Finset.mem_coe] at hq ⊢
        refine ⟨(a - 1, b - 1), ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, ?_⟩
        ext <;> dsimp <;> omega
      · intro _ _; rfl
    have hhi_card : pairsHi.card = N - 1 := by
      have hhi_eq : pairsHi = (Finset.range (N - 1)).image (fun i => (i, N - 1)) := by
        ext ⟨a, b⟩
        simp only [pairsHi, pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨ha, hb⟩, hab⟩, rfl⟩
          exact ⟨a, hab, rfl, rfl⟩
        · rintro ⟨i, hi, rfl, rfl⟩
          exact ⟨⟨⟨by omega, by omega⟩, hi⟩, rfl⟩
      rw [hhi_eq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
        Finset.card_range]
    have hhi_eq :
        (∏ p ∈ pairsHi, (r (p.2 + 1) - r (p.1 + 1))) =
          (-1 : E) ^ (N - 1) * ∏ q ∈ pairsZero, (r q.2 - r q.1) := by
      have hneg_prod :
          (∏ p ∈ pairsHi, (r (p.2 + 1) - r (p.1 + 1))) =
            ∏ p ∈ pairsHi, ((-1 : E) * (r (p.1 + 1) - r 0)) := by
        refine Finset.prod_congr rfl fun ⟨a, b⟩ hp => ?_
        simp only [pairsHi, Finset.mem_filter] at hp
        have hbN : b + 1 = N := by omega
        rw [hbN, hr_N]
        ring
      rw [hneg_prod, Finset.prod_mul_distrib, Finset.prod_const, hhi_card]
      congr 1
      refine Finset.prod_nbij (fun p => (0, p.1 + 1)) ?_ ?_ ?_ ?_
      · intro ⟨a, b⟩ hp
        dsimp only [pairsHi, pairs, pairsZero] at hp ⊢
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
        exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, trivial⟩
      · intro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
        dsimp only [pairsHi] at hp₁ hp₂
        rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
        simp only [Prod.mk.injEq] at heq
        ext <;> dsimp <;> omega
      · intro ⟨a, b⟩ hq
        dsimp only [pairsZero, pairs, pairsHi] at hq ⊢
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Set.mem_image, Finset.mem_coe] at hq ⊢
        refine ⟨(b - 1, N - 1), ⟨⟨⟨by omega, by omega⟩, by omega⟩, rfl⟩, ?_⟩
        ext <;> dsimp <;> omega
      · intro _ _; rfl
    have hodd_pow : (-1 : E) ^ (N - 1) = -1 := by
      have hN1 : N - 1 = 2 * (2 * m - 1) + 1 := by dsimp [N]; omega
      rw [hN1, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    have hcube_eq : δ ^ 3 = -δ := by
      rw [hfrob_δ, hsplit_frob, hhi_eq, hlo_eq, hodd_pow, hsplit_orig]
      ring
    have hmul : δ * (δ ^ 2) = δ * (-1) := by
      calc δ * (δ ^ 2) = δ ^ 3 := by ring
        _ = -δ := hcube_eq
        _ = δ * (-1) := by ring
    exact mul_left_cancel₀ hδ_ne hmul
  -- Computation B: `δ ^ 2 = +1` from `g' = t³` and `g(0) = 1`.
  have hδ_sq_one : δ ^ 2 = 1 := by
    have hderiv_eval : ∀ i ∈ Finset.range N,
        (r i) ^ 3 = ∏ k ∈ (Finset.range N).erase i, (r i - r k) := by
      intro i hi
      let Q_i : E[X] := ∏ k ∈ (Finset.range N).erase i, (X - C (r k))
      have hfac_i : g.map j = (X - C (r i)) * Q_i := by
        rw [hsplit, ← Finset.mul_prod_erase _ _ hi]
      have hder_lhs : (g.map j).derivative = X ^ 3 := by
        rw [Polynomial.derivative_map, hg_deriv]
        simp [tVar]
      have hder_rhs : (g.map j).derivative = Q_i + (X - C (r i)) * Q_i.derivative := by
        rw [hfac_i, Polynomial.derivative_mul, Polynomial.derivative_sub,
          Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul]
      have hev := congr_arg (Polynomial.eval (r i)) (hder_lhs.symm.trans hder_rhs)
      simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, sub_self,
        zero_mul, add_zero] at hev
      rw [hev]
      dsimp [Q_i]
      rw [Polynomial.eval_prod]
      refine Finset.prod_congr rfl fun k _ => by simp
    have hprod_roots : (∏ k ∈ Finset.range N, r k) = 1 := by
      have hev0 := congr_arg (Polynomial.eval 0) hsplit
      rw [Polynomial.eval_map, Polynomial.eval₂_at_zero, hg_const, map_one,
        Polynomial.eval_prod] at hev0
      have hrhs : (∏ k ∈ Finset.range N, (X - C (r k)).eval (0 : E)) =
          (-1 : E) ^ N * ∏ k ∈ Finset.range N, r k := by
        have h1 : ∀ k : ℕ, (X - C (r k)).eval (0 : E) = (-1 : E) * r k := by
          intro k; simp; ring
        simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      rw [hrhs] at hev0
      have heven_N : (-1 : E) ^ N = 1 := by
        dsimp [N]
        have : 4 * m = 2 * (2 * m) := by ring
        rw [this, pow_mul, neg_one_sq, one_pow]
      rw [heven_N, one_mul] at hev0
      exact hev0.symm
    have hlhs_one : (∏ i ∈ Finset.range N, (r i) ^ 3) = 1 := by
      rw [Finset.prod_pow, hprod_roots, one_pow]
    -- Relate `∏_{i < N} ∏_{k ≠ i} (r i - r k)` to `(-1)^pairs.card * δ² = δ²`.
    let offDiag : Finset (ℕ × ℕ) :=
      ((Finset.range N) ×ˢ (Finset.range N)).filter (fun p => p.1 ≠ p.2)
    have hoff_prod :
        (∏ i ∈ Finset.range N, ∏ k ∈ (Finset.range N).erase i, (r i - r k)) =
          ∏ p ∈ offDiag, (r p.1 - r p.2) := by
      dsimp [offDiag]
      rw [Finset.prod_filter, Finset.prod_product]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Finset.prod_filter]
      congr 1
      ext k
      simp [eq_comm, and_comm]
    have hoff_split :
        (∏ p ∈ offDiag, (r p.1 - r p.2)) =
          (∏ p ∈ offDiag.filter (fun p => p.1 < p.2), (r p.1 - r p.2)) *
            (∏ p ∈ offDiag.filter (fun p => ¬ p.1 < p.2), (r p.1 - r p.2)) :=
      (Finset.prod_filter_mul_prod_filter_not offDiag (fun p => p.1 < p.2) _).symm
    have hlt_eq_pairs : offDiag.filter (fun p => p.1 < p.2) = pairs := by
      ext ⟨a, b⟩
      simp only [offDiag, pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨fun ⟨⟨hab, _⟩, hlt⟩ => ⟨hab, hlt⟩, fun ⟨hab, hlt⟩ => ⟨⟨hab, by omega⟩, hlt⟩⟩
    have hgt_eq_δ :
        (∏ p ∈ offDiag.filter (fun p => ¬ p.1 < p.2), (r p.1 - r p.2)) = δ := by
      dsimp [δ]
      refine (Finset.prod_nbij Prod.swap ?_ ?_ ?_ ?_).symm
      · intro ⟨a, b⟩ hp
        dsimp only [pairs, offDiag, Prod.swap] at hp ⊢
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
        exact ⟨⟨⟨hp.1.2, hp.1.1⟩, by omega⟩, by omega⟩
      · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
        simp only [Prod.swap, Prod.mk.injEq] at heq
        ext <;> dsimp <;> omega
      · intro ⟨a, b⟩ hq
        dsimp only [offDiag, pairs] at hq ⊢
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Set.mem_image, Finset.mem_coe] at hq ⊢
        refine ⟨(b, a), ⟨⟨hq.1.1.2, hq.1.1.1⟩, by omega⟩, rfl⟩
      · intro _ _; rfl
    have hlt_eq_sign_δ :
        (∏ p ∈ pairs, (r p.1 - r p.2)) = (-1 : E) ^ pairs.card * δ := by
      have hrew : ∀ p : ℕ × ℕ, r p.1 - r p.2 = (-1 : E) * (r p.2 - r p.1) := fun _ => by ring
      simp_rw [hrew, Finset.prod_mul_distrib, Finset.prod_const]
      rfl
    have hpairs_even : (-1 : E) ^ pairs.card = 1 := by
      rcases even_upper_triangle_card_mul_four m with ⟨s, hs⟩
      dsimp [pairs, N]
      rw [hs, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hchain : (1 : E) = δ ^ 2 := by
      calc (1 : E) = ∏ i ∈ Finset.range N, (r i) ^ 3 := hlhs_one.symm
        _ = ∏ i ∈ Finset.range N, ∏ k ∈ (Finset.range N).erase i, (r i - r k) :=
          Finset.prod_congr rfl hderiv_eval
        _ = ∏ p ∈ offDiag, (r p.1 - r p.2) := hoff_prod
        _ = (∏ p ∈ pairs, (r p.1 - r p.2)) * δ := by
          rw [hoff_split, hlt_eq_pairs, hgt_eq_δ]
        _ = ((-1 : E) ^ pairs.card * δ) * δ := by rw [hlt_eq_sign_δ]
        _ = δ ^ 2 := by rw [hpairs_even, one_mul, sq]
    exact hchain.symm
  -- `-1 = δ² = 1` implies `(2 : E) = 0`, contradicting characteristic `3`!
  have h1_eq_neg1 : (-1 : E) = 1 := hδ_sq_neg.symm.trans hδ_sq_one
  have h2_zero : (2 : E) = 0 := by
    calc (2 : E) = 1 + 1 := by norm_num
      _ = 1 + (-1) := by rw [h1_eq_neg1]
      _ = 0 := by ring
  exact htwo_ne h2_zero

/-! ## Universal Reducibility of `swanPoly.eval u` Across All `u ∈ 𝔽₃[t]` -/

private theorem not_isUnit_of_pos_natDegree {p : F3Poly} (hp : 0 < p.natDegree) :
    ¬ IsUnit p := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  intro hu
  have := Polynomial.natDegree_eq_zero_of_isUnit hu
  omega

/-- **Universal Specialization Reducibility of `swanPoly = X¹² + t⁴ + t³` over `𝔽₃[t]`**:
For **every** polynomial `u ∈ 𝔽₃[t]`, `swanPoly.eval u` is not irreducible in `𝔽₃[t]`. -/
theorem not_irreducible_swanPoly_eval (u : F3Poly) :
    ¬ Irreducible (swanPoly.eval u) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [swanPoly_eval]
  by_cases hu0 : u = 0
  · subst hu0
    intro hirr
    have hfac : (0 : F3Poly) ^ 12 + (tVar ^ 4 + tVar ^ 3) = tVar * (tVar ^ 2 * (tVar + 1)) := by
      ring
    rcases hirr.isUnit_or_isUnit hfac with hu1 | hu2
    · exact not_isUnit_of_pos_natDegree (by simp [tVar]) hu1
    · have hd2 : (tVar ^ 2 * (tVar + 1)).natDegree = 3 := by
        have h1 : (tVar ^ 2 : F3Poly) ≠ 0 := pow_ne_zero 2 (Polynomial.X_ne_zero)
        have h2 : (tVar + 1 : F3Poly) ≠ 0 := by
          intro h; have := congr_arg (Polynomial.eval 0) h; simp [tVar] at this
        rw [Polynomial.natDegree_mul h1 h2]
        have hd_t1 : (tVar + 1 : F3Poly).natDegree = 1 := by
          dsimp [tVar]; exact Polynomial.natDegree_X_add_C (1 : ZMod 3)
        rw [hd_t1]
        simp [tVar]
      exact not_isUnit_of_pos_natDegree (by omega) hu2
  · by_cases hdeg0 : u.natDegree = 0
    · intro hirr
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0] at hu0 hirr
      have hc0 : u.coeff 0 ≠ 0 := fun h0 => hu0 (by simp [h0])
      have hc12 : (Polynomial.C (u.coeff 0) : F3Poly) ^ 12 = 1 := by
        rw [← map_pow, zmod3_pow_twelve_of_ne_zero hc0, map_one]
      rw [hc12] at hirr
      have hfac : (1 : F3Poly) + (tVar ^ 4 + tVar ^ 3) =
          (tVar - 1) * (tVar ^ 3 - tVar ^ 2 - tVar - 1) := by
        have h3 : (3 : F3Poly) = 0 := by
          have h3z : (3 : ZMod 3) = 0 := ZMod.natCast_self 3
          calc (3 : F3Poly) = Polynomial.C (3 : ZMod 3) := rfl
            _ = Polynomial.C 0 := by rw [h3z]
            _ = 0 := Polynomial.C_0
        calc (1 : F3Poly) + (tVar ^ 4 + tVar ^ 3)
          _ = (tVar - 1) * (tVar ^ 3 - tVar ^ 2 - tVar - 1) + 3 * tVar ^ 3 := by ring
          _ = (tVar - 1) * (tVar ^ 3 - tVar ^ 2 - tVar - 1) := by rw [h3, zero_mul, add_zero]
      rcases hirr.isUnit_or_isUnit hfac with hu1 | hu2
      · have hd1 : (tVar - 1 : F3Poly).natDegree = 1 := by
          dsimp [tVar]; exact Polynomial.natDegree_X_sub_C (1 : ZMod 3)
        exact not_isUnit_of_pos_natDegree (by omega) hu1
      · have hd3 : (tVar ^ 3 - tVar ^ 2 - tVar - 1 : F3Poly).natDegree = 3 := by
          have heq : (tVar ^ 3 - tVar ^ 2 - tVar - 1 : F3Poly) =
              tVar ^ 3 + (-(tVar ^ 2 + tVar + 1)) := by ring
          have hlt : (-(tVar ^ 2 + tVar + 1) : F3Poly).degree < (tVar ^ 3 : F3Poly).degree := by
            have hd_t3 : (tVar ^ 3 : F3Poly).degree = ((3 : ℕ) : WithBot ℕ) := by
              dsimp [tVar]; exact Polynomial.degree_X_pow 3
            have hd_t2 : (tVar ^ 2 : F3Poly).degree = ((2 : ℕ) : WithBot ℕ) := by
              dsimp [tVar]; exact Polynomial.degree_X_pow 2
            have hd_t1 : (tVar : F3Poly).degree = ((1 : ℕ) : WithBot ℕ) :=
              Polynomial.degree_X
            rw [Polynomial.degree_neg, hd_t3]
            refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
            · refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
              · rw [hd_t2]; exact WithBot.coe_lt_coe.mpr (by omega)
              · rw [hd_t1]; exact WithBot.coe_lt_coe.mpr (by omega)
            · exact lt_of_le_of_lt Polynomial.degree_one_le (WithBot.coe_lt_coe.mpr (by omega))
          rw [heq, Polynomial.natDegree_add_eq_left_of_degree_lt hlt]
          simp [tVar]
        exact not_isUnit_of_pos_natDegree (by omega) hu2
    · have hdeg_pos : 1 ≤ u.natDegree := by omega
      have hu_lc12 : (u ^ 12).Monic := by
        rw [Polynomial.Monic.def, Polynomial.leadingCoeff_pow]
        exact zmod3_pow_twelve_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hu0)
      have hu12_deg : (u ^ 12).natDegree = 12 * u.natDegree := by
        rw [Polynomial.natDegree_pow]
      have ht43_deg : (tVar ^ 4 + tVar ^ 3 : F3Poly).degree < (u ^ 12).degree := by
        rw [Polynomial.degree_eq_natDegree hu_lc12.ne_zero, hu12_deg]
        refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
        · dsimp [tVar]
          rw [Polynomial.degree_X_pow]
          exact (WithBot.coe_lt_coe (a := 4) (b := 12 * u.natDegree)).mpr (by omega)
        · dsimp [tVar]
          rw [Polynomial.degree_X_pow]
          exact (WithBot.coe_lt_coe (a := 3) (b := 12 * u.natDegree)).mpr (by omega)
      let g : F3Poly := u ^ 12 + (tVar ^ 4 + tVar ^ 3)
      have hg_mon : g.Monic := hu_lc12.add_of_left ht43_deg
      have hg_deg : g.natDegree = 4 * (3 * u.natDegree) := by
        dsimp [g]
        rw [Polynomial.natDegree_add_eq_left_of_degree_lt ht43_deg, hu12_deg]
        ring
      by_cases hu_ev0 : u.eval 0 = 0
      · intro hirr
        have hg_ev0 : g.eval 0 = 0 := by
          dsimp [g, tVar]
          simp [hu_ev0]
        have hdvd_X : tVar ∣ g := by
          have : (Polynomial.X - Polynomial.C (0 : ZMod 3)) ∣ g :=
            Polynomial.dvd_iff_isRoot.mpr hg_ev0
          simpa [tVar] using this
        rcases hdvd_X with ⟨q, hq⟩
        have hq_ne : q ≠ 0 := fun h0 => hg_mon.ne_zero (by rw [hq, h0, mul_zero])
        have ht_ne : tVar ≠ 0 := Polynomial.X_ne_zero
        have hdeg_mul := Polynomial.natDegree_mul ht_ne hq_ne
        rw [← hq, hg_deg] at hdeg_mul
        have ht_deg : tVar.natDegree = 1 := Polynomial.natDegree_X
        rcases hirr.isUnit_or_isUnit hq with hu1 | hu2
        · exact not_isUnit_of_pos_natDegree (by omega) hu1
        · exact not_isUnit_of_pos_natDegree (by omega) hu2
      · have hg_const : g.coeff 0 = 1 := by
          rw [Polynomial.coeff_zero_eq_eval_zero]
          dsimp [g, tVar]
          rw [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_add,
            Polynomial.eval_pow, Polynomial.eval_pow, Polynomial.eval_X,
            zmod3_pow_twelve_of_ne_zero hu_ev0]
          ring
        have hg_deriv : g.derivative = tVar ^ 3 := by
          dsimp [g, tVar]
          simp only [Polynomial.derivative_add, Polynomial.derivative_pow,
            Polynomial.derivative_X, mul_one]
          have h12z : ((12 : ℕ) : ZMod 3) = 0 := by
            have : (12 : ℕ) = 3 * 4 := rfl
            rw [this, Nat.cast_mul, ZMod.natCast_self, zero_mul]
          have h4z : ((4 : ℕ) : ZMod 3) = 1 := by
            have : (4 : ℕ) = 3 + 1 := rfl
            rw [this, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
          have h3z : ((3 : ℕ) : ZMod 3) = 0 := ZMod.natCast_self 3
          rw [h12z, h4z, h3z]
          simp
        exact not_irreducible_of_monic_deg_mul_four_deriv_X_cube
          (m := 3 * u.natDegree) (by omega) hg_mon hg_deg hg_const hg_deriv

/-- Naive function-field Bunyakovsky / Schinzel Hypothesis H over `𝔽₃[t]`: every monic irreducible
non-constant polynomial `F ∈ (𝔽₃[t])[X]` with no fixed non-unit divisor in `𝔽₃[t]` takes at least
one irreducible value `F(u)` for `u ∈ 𝔽₃[t]`. -/
def NaiveFunctionFieldHypothesisHF3 : Prop :=
  ∀ F : Polynomial F3Poly,
    0 < F.natDegree → F.Monic → Irreducible F →
    (∀ π : F3Poly, ¬ IsUnit π → ∃ u : F3Poly, ¬ (π ∣ F.eval u)) →
    ∃ u : F3Poly, Irreducible (F.eval u)

/-- **Unconditional Refutation of Naive Hypothesis H in `𝔽₃[t][X]`**:
`swanPoly = X¹² + (t⁴ + t³)` satisfies every hypothesis of Bunyakovsky / Schinzel Hypothesis H over
`𝔽₃[t]` yet takes **zero** irreducible values on `𝔽₃[t]`. -/
theorem naiveFunctionFieldHypothesisHF3_false :
    ¬ NaiveFunctionFieldHypothesisHF3 := by
  intro h
  have hdeg : 0 < swanPoly.natDegree := by rw [swanPoly_natDegree]; decide
  obtain ⟨u, hu⟩ := h swanPoly hdeg swanPoly_monic swanPoly_irreducible swanPoly_noFixedNonUnitDivisor
  exact not_irreducible_swanPoly_eval u hu

end

end TruthMines.SchinzelHypothesisH
