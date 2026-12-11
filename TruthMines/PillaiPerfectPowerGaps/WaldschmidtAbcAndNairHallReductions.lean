import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Factorization.Basic
import TruthMines.PillaiPerfectPowerGaps.Defs

set_option autoImplicit false

namespace TruthMines.PillaiPerfectPowerGaps

/-!
# Conditional Reductions of Pillai's Conjecture: Waldschmidt `abc` and Mohan Nair Weak Hall

Machine-checked pure-kernel proofs of the two primary conditional reductions of Pillai's conjecture
in the Diophantine literature:

1. **Waldschmidt's `abc` → Quantitative Pillai Reduction** (Michel Waldschmidt, `arXiv:0908.4031v1`,
   Section 6.1): including the full non-coprime `d = gcd(a^x, b^y)` radical inequality
   `natRadical ((b^y / d) * (c / d) * (a^x / d)) * d ≤ a * b * c` and showing that a single
   rational `abc` instance at exponent `ε = 1 / 10` (`C^10 ≤ K * rad(A*B*C)^11`) uniformly bounds
   `(a^x)^5 ≤ (K * c^11)^6` for all `(x, y) ≠ (2, 2)` and hence implies `PillaiTupleConjecture`.
2. **Mohan Nair's Weak Hall → High-Exponent Pillai Reduction** (M. Nair, *Quart. J. Math. Oxford*
   29:483–487, 1978): multiplying `b^y + c = a^x` by `a^u * b^v` (`u ∈ {0, 2, 4}`, `v ∈ {0, 3}`)
   produces `X^3 = Y^2 + c * a^u * b^v` with `a^x ≤ X^3`, so Weak Hall at any rational exponent
   `1 / E` (`X^3 ≤ K_H * (X^3 - Y^2)^E`) bounds `a^x ≤ (K_H * c^E)^2` whenever `x ≥ 14*E` and
   `y ≥ 14*E`, strictly reducing `PillaiTupleConjecture` to bounded-minimum-exponent superelliptic
   finiteness `min(x, y) < 14*E`.
-/

/-- The radical `rad(n)` of a natural number `n`, defined as the product of its distinct prime
divisors (`rad(0) = 1`, `rad(1) = 1`). -/
def natRadical (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p

theorem prod_primes_dvd_nat {T : Finset ℕ} {n : ℕ}
    (hprime : ∀ p ∈ T, Nat.Prime p) (hdvd : ∀ p ∈ T, p ∣ n) :
    (∏ p ∈ T, p) ∣ n := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T' hp_not ih =>
      rw [Finset.prod_insert hp_not]
      have hp : Nat.Prime p := hprime p (Finset.mem_insert_self p T')
      have hpn : p ∣ n := hdvd p (Finset.mem_insert_self p T')
      have ih_dvd : (∏ q ∈ T', q) ∣ n :=
        ih (fun q hq => hprime q (Finset.mem_insert_of_mem hq))
           (fun q hq => hdvd q (Finset.mem_insert_of_mem hq))
      have hcop : Nat.Coprime p (∏ q ∈ T', q) := by
        have hq_cop : ∀ q ∈ T', Nat.Coprime p q := by
          intro q hq
          have hq_p : Nat.Prime q := hprime q (Finset.mem_insert_of_mem hq)
          have hne : p ≠ q := fun heq => hp_not (heq ▸ hq)
          exact hp.coprime_iff_not_dvd.mpr fun hpq =>
            hne ((hq_p.dvd_iff_eq hp.ne_one).mp hpq).symm
        clear ih ih_dvd hprime hdvd hp_not
        induction T' using Finset.induction_on with
        | empty => simp
        | @insert r S hr_not ihS =>
            rw [Finset.prod_insert hr_not]
            exact (hq_cop r (Finset.mem_insert_self r S)).mul_right
              (ihS fun q hq => hq_cop q (Finset.mem_insert_of_mem hq))
      exact hcop.mul_dvd_of_dvd_of_dvd hpn ih_dvd

theorem natRadical_pos (n : ℕ) : 1 ≤ natRadical n :=
  Finset.one_le_prod fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

theorem natRadical_le_self {n : ℕ} (hn : 1 ≤ n) : natRadical n ≤ n := by
  refine Nat.le_of_dvd hn (prod_primes_dvd_nat ?_ ?_)
  · intro p hp; exact Nat.prime_of_mem_primeFactors hp
  · intro p hp; exact Nat.dvd_of_mem_primeFactors hp

theorem natRadical_mul_le (u v : ℕ) : natRadical (u * v) ≤ natRadical u * natRadical v := by
  classical
  by_cases huv : u * v = 0
  · rw [huv]
    have hrad0 : natRadical 0 = 1 := by simp [natRadical]
    rw [hrad0]
    exact Nat.mul_le_mul (natRadical_pos u) (natRadical_pos v)
  · have hsub : (u * v).primeFactors ⊆ u.primeFactors ∪ v.primeFactors := by
      intro p hp
      have hp_p : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
      have hdvd : p ∣ u * v := Nat.dvd_of_mem_primeFactors hp
      have hu0 : u ≠ 0 := fun h0 => huv (by simp [h0])
      have hv0 : v ≠ 0 := fun h0 => huv (by simp [h0])
      rcases hp_p.dvd_mul.mp hdvd with hdu | hdv
      · exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hp_p, hdu, hu0⟩)
      · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp_p, hdv, hv0⟩)
    have hle_union : (∏ p ∈ (u * v).primeFactors, p) ≤
        ∏ p ∈ u.primeFactors ∪ v.primeFactors, p := by
      refine Finset.prod_le_prod_of_subset_of_one_le hsub ?_
      intro p hp _
      rcases Finset.mem_union.mp hp with hpu | hpv
      · exact (Nat.prime_of_mem_primeFactors hpu).pos
      · exact (Nat.prime_of_mem_primeFactors hpv).pos
    have hunion_mul : (∏ p ∈ u.primeFactors ∪ v.primeFactors, p) ≤
        (∏ p ∈ u.primeFactors, p) * (∏ p ∈ v.primeFactors, p) := by
      have hid := Finset.prod_union_inter (s₁ := u.primeFactors) (s₂ := v.primeFactors)
        (f := fun p => p)
      have hinter_pos : 1 ≤ ∏ p ∈ u.primeFactors ∩ v.primeFactors, p :=
        Finset.one_le_prod fun p hp =>
          (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos
      calc
        ∏ p ∈ u.primeFactors ∪ v.primeFactors, p
            ≤ (∏ p ∈ u.primeFactors ∪ v.primeFactors, p) *
              (∏ p ∈ u.primeFactors ∩ v.primeFactors, p) :=
            Nat.le_mul_of_pos_right _ hinter_pos
        _ = (∏ p ∈ u.primeFactors, p) * (∏ p ∈ v.primeFactors, p) := hid
    exact le_trans hle_union hunion_mul

theorem natRadical_le_base_of_dvd_pow {D a x : ℕ} (ha : 1 ≤ a) (_hD : 1 ≤ D)
    (hdvd : D ∣ a ^ x) : natRadical D ≤ a := by
  classical
  have hsub : D.primeFactors ⊆ a.primeFactors := by
    intro p hp
    have hp_p : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hpD : p ∣ D := Nat.dvd_of_mem_primeFactors hp
    have hpa : p ∣ a := hp_p.dvd_of_dvd_pow (dvd_trans hpD hdvd)
    exact Nat.mem_primeFactors.mpr ⟨hp_p, hpa, by omega⟩
  have hle_rad : natRadical D ≤ natRadical a := by
    refine Finset.prod_le_prod_of_subset_of_one_le hsub ?_
    intro p hp _
    exact (Nat.prime_of_mem_primeFactors hp).pos
  exact le_trans hle_rad (natRadical_le_self ha)

/-- **Waldschmidt's Non-Coprime Pillai GCD Radical Inequality**:
Given `b^y + c = a^x` with `a, b, c ≥ 1` and `d = gcd(a^x, b^y)`, the reduced triple
`(A, B, C) = (b^y / d, c / d, a^x / d)` satisfies `1 ≤ A`, `1 ≤ B`, `A + B = C`, `Coprime A B`,
`d * C = a^x`, and `natRadical (A * B * C) * d ≤ a * b * c`. -/
theorem waldschmidt_pillai_gcd_reduction {a b x y c : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hsum : b ^ y + c = a ^ x) :
    let d := Nat.gcd (a ^ x) (b ^ y)
    let A := b ^ y / d
    let B := c / d
    let C := a ^ x / d
    1 ≤ d ∧ 1 ≤ A ∧ 1 ≤ B ∧ A + B = C ∧ Nat.Coprime A B ∧ d * C = a ^ x ∧
      natRadical (A * B * C) * d ≤ a * b * c := by
  have hax_pos : 1 ≤ a ^ x := Nat.one_le_pow x a ha
  have hby_pos : 1 ≤ b ^ y := Nat.one_le_pow y b hb
  set d := Nat.gcd (a ^ x) (b ^ y)
  have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_left (b ^ y) hax_pos
  have hd_ax : d ∣ a ^ x := Nat.gcd_dvd_left (a ^ x) (b ^ y)
  have hd_by : d ∣ b ^ y := Nat.gcd_dvd_right (a ^ x) (b ^ y)
  have hd_c : d ∣ c := (Nat.dvd_add_iff_right hd_by).mpr (hsum ▸ hd_ax)
  set A := b ^ y / d
  set B := c / d
  set C := a ^ x / d
  have hdA : d * A = b ^ y := Nat.mul_div_cancel' hd_by
  have hdB : d * B = c := Nat.mul_div_cancel' hd_c
  have hdC : d * C = a ^ x := Nat.mul_div_cancel' hd_ax
  have hA_pos : 1 ≤ A := Nat.div_pos (Nat.le_of_dvd hby_pos hd_by) hd_pos
  have hB_pos : 1 ≤ B := Nat.div_pos (Nat.le_of_dvd hc hd_c) hd_pos
  have hABC : A + B = C := by
    refine Nat.eq_of_mul_eq_mul_left hd_pos ?_
    rw [mul_add, hdA, hdB, hdC, hsum]
  have hcop_CA : Nat.Coprime C A := Nat.coprime_div_gcd_div_gcd hd_pos
  have hcop_AB : Nat.Coprime A B := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hdv1 : Nat.gcd A B ∣ A := Nat.gcd_dvd_left A B
    have hdv2 : Nat.gcd A B ∣ C := hABC ▸ dvd_add hdv1 (Nat.gcd_dvd_right A B)
    have hdv_gcd : Nat.gcd A B ∣ Nat.gcd C A := Nat.dvd_gcd hdv2 hdv1
    rw [hcop_CA.gcd_eq_one] at hdv_gcd
    exact Nat.eq_one_of_dvd_one hdv_gcd
  have hradA : natRadical A ≤ b :=
    natRadical_le_base_of_dvd_pow hb hA_pos ⟨d, by rw [mul_comm, hdA]⟩
  have hradC : natRadical C ≤ a :=
    natRadical_le_base_of_dvd_pow ha (by omega) ⟨d, by rw [mul_comm, hdC]⟩
  have hradB : natRadical B ≤ B := natRadical_le_self hB_pos
  have hrad_abc : natRadical (A * B * C) * d ≤ a * b * c := by
    calc
      natRadical (A * B * C) * d
          ≤ (natRadical (A * B) * natRadical C) * d :=
          Nat.mul_le_mul_right d (natRadical_mul_le (A * B) C)
      _ ≤ (natRadical A * natRadical B * natRadical C) * d :=
          Nat.mul_le_mul_right d (Nat.mul_le_mul_right _ (natRadical_mul_le A B))
      _ ≤ (b * B * a) * d :=
          Nat.mul_le_mul_right d (Nat.mul_le_mul (Nat.mul_le_mul hradA hradB) hradC)
      _ = a * b * (d * B) := by ring
      _ = a * b * c := by rw [hdB]
  exact ⟨hd_pos, hA_pos, hB_pos, hABC, hcop_AB, hdC, hrad_abc⟩

/-- Rational-exponent `abc` hypothesis at `ε = 1 / 10` (`C^10 ≤ K * rad(A*B*C)^11`), strictly
weaker than the full `∀ ε > 0` `abc` conjecture. -/
def AbcAtOneTenth : Prop :=
  ∃ K : ℕ, 1 ≤ K ∧ ∀ A B C : ℕ,
    1 ≤ A → 1 ≤ B → A + B = C → Nat.Coprime A B →
      C ^ 10 ≤ K * (natRadical (A * B * C)) ^ 11

/-- **Waldschmidt's Quantitative Pillai Bound from `abc` at `ε = 1 / 10`**:
Under `C^10 ≤ K * rad(A*B*C)^11`, every Pillai solution `b^y + c = a^x` (`a, b, x, y ≥ 2`, `c ≥ 1`)
with `(x, y) ≠ (2, 2)` satisfies `(a^x)^5 ≤ (K * c^11)^6`. -/
theorem quantitative_pillai_of_abc_one_tenth {K c a b x y : ℕ}
    (_hK : 1 ≤ K) (hc : 1 ≤ c)
    (habc : ∀ A B C : ℕ, 1 ≤ A → 1 ≤ B → A + B = C → Nat.Coprime A B →
      C ^ 10 ≤ K * (natRadical (A * B * C)) ^ 11)
    (hsol : IsPillaiTuple c (a, b, x, y))
    (hne22 : ¬ (x = 2 ∧ y = 2)) :
    (a ^ x) ^ 5 ≤ (K * c ^ 11) ^ 6 := by
  rcases hsol with ⟨ha, hb, hx, hy, hsum⟩
  obtain ⟨hd_pos, hA_pos, hB_pos, hABC, hcop_AB, hdC, hrad_le⟩ :=
    waldschmidt_pillai_gcd_reduction (by omega) (by omega) hc hsum
  set d := Nat.gcd (a ^ x) (b ^ y)
  set A := b ^ y / d
  set B := c / d
  set C := a ^ x / d
  have habc_inst : C ^ 10 ≤ K * (natRadical (A * B * C)) ^ 11 :=
    habc A B C hA_pos hB_pos hABC hcop_AB
  have hax10 : (a ^ x) ^ 10 ≤ (K * c ^ 11) * a ^ 11 * b ^ 11 := by
    have hd_le_d11 : d ^ 10 ≤ d ^ 11 :=
      Nat.pow_le_pow_right hd_pos (by decide)
    calc
      (a ^ x) ^ 10 = d ^ 10 * C ^ 10 := by rw [← hdC, mul_pow]
      _ ≤ d ^ 11 * (K * (natRadical (A * B * C)) ^ 11) :=
          Nat.mul_le_mul hd_le_d11 habc_inst
      _ = K * (natRadical (A * B * C) * d) ^ 11 := by rw [mul_pow]; ring
      _ ≤ K * (a * b * c) ^ 11 :=
          Nat.mul_le_mul_left K (Nat.pow_le_pow_left hrad_le 11)
      _ = (K * c ^ 11) * a ^ 11 * b ^ 11 := by rw [mul_pow, mul_pow]; ring
  have hexp_ineq : 66 * x * (x + y) ≤ 55 * x ^ 2 * y := by
    have h65 : 6 * (x + y) ≤ 5 * (x * y) := by
      rcases eq_or_lt_of_le hx with rfl | hx3
      · have hy3 : 3 ≤ y := by omega
        omega
      · rcases eq_or_lt_of_le hy with rfl | hy3
        · omega
        · have h6y : 6 * y ≤ 2 * (x * y) := by
            calc
              6 * y ≤ (2 * x) * y := Nat.mul_le_mul_right y (by omega)
              _ = 2 * (x * y) := by ring
          have h6x : 6 * x ≤ 2 * (x * y) := by
            calc
              6 * x = x * 6 := by ring
              _ ≤ x * (2 * y) := Nat.mul_le_mul_left x (by omega)
              _ = 2 * (x * y) := by ring
          omega
    have h11 : 66 * (x + y) ≤ 55 * (x * y) := by
      have := Nat.mul_le_mul_left 11 h65
      omega
    calc
      66 * x * (x + y) = x * (66 * (x + y)) := by ring
      _ ≤ x * (55 * (x * y)) := Nat.mul_le_mul_left x h11
      _ = 55 * x ^ 2 * y := by ring
  set M := K * c ^ 11
  have hby_le_ax : b ^ y ≤ a ^ x := by omega
  have hpow_6xy : a ^ (60 * x ^ 2 * y) ≤ M ^ (6 * x * y) * a ^ (66 * x * (x + y)) := by
    have h1 := Nat.pow_le_pow_left hax10 (6 * x * y)
    calc
      a ^ (60 * x ^ 2 * y) = ((a ^ x) ^ 10) ^ (6 * x * y) := by
        rw [← pow_mul, ← pow_mul]; congr 1; ring
      _ ≤ (M * a ^ 11 * b ^ 11) ^ (6 * x * y) := h1
      _ = M ^ (6 * x * y) * a ^ (66 * x * y) * (b ^ y) ^ (66 * x) := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
        ring_nf
      _ ≤ M ^ (6 * x * y) * a ^ (66 * x * y) * (a ^ x) ^ (66 * x) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hby_le_ax (66 * x))
      _ = M ^ (6 * x * y) * a ^ (66 * x * (x + y)) := by
        rw [← pow_mul, mul_assoc, ← pow_add]
        congr 2; ring
  have hcancel : a ^ (5 * x ^ 2 * y) ≤ M ^ (6 * x * y) := by
    have hpos_a : 0 < a ^ (66 * x * (x + y)) := pow_pos (by omega) _
    refine Nat.le_of_mul_le_mul_right ?_ hpos_a
    calc
      a ^ (5 * x ^ 2 * y) * a ^ (66 * x * (x + y))
          = a ^ (5 * x ^ 2 * y + 66 * x * (x + y)) := (pow_add _ _ _).symm
      _ ≤ a ^ (60 * x ^ 2 * y) :=
          Nat.pow_le_pow_right (by omega) (by
            calc
              5 * x ^ 2 * y + 66 * x * (x + y)
                  ≤ 5 * x ^ 2 * y + 55 * x ^ 2 * y := Nat.add_le_add_left hexp_ineq _
              _ = 60 * x ^ 2 * y := by ring)
      _ ≤ M ^ (6 * x * y) * a ^ (66 * x * (x + y)) := hpow_6xy
  have hxy_ne : x * y ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  refine (Nat.pow_le_pow_iff_left hxy_ne).mp ?_
  calc
    ((a ^ x) ^ 5) ^ (x * y) = a ^ (5 * x ^ 2 * y) := by
      rw [← pow_mul, ← pow_mul]; congr 1; ring
    _ ≤ M ^ (6 * x * y) := hcancel
    _ = (M ^ 6) ^ (x * y) := by rw [← pow_mul]; congr 1; ring

/-- **Waldschmidt's Theorem (`abc` → Pillai's Conjecture)**:
The single rational-exponent `abc` hypothesis `AbcAtOneTenth` implies `PillaiTupleConjecture`
(and hence all three equivalent formulations of Pillai's conjecture). -/
theorem pillaiTupleConjecture_of_abcAtOneTenth (habc : AbcAtOneTenth) :
    PillaiTupleConjecture := by
  rcases habc with ⟨K, hK, habc_fn⟩
  intro c hc
  set B := max ((c + 1) ^ 2) ((K * c ^ 11) ^ 6)
  refine (finite_quad_box B).subset ?_
  rintro ⟨a, b, x, y⟩ hsol
  have hax_le : a ^ x ≤ B := by
    by_cases h22 : x = 2 ∧ y = 2
    · rcases h22 with ⟨rfl, rfl⟩
      rcases hsol with ⟨_, _, _, _, hsum⟩
      have h4 := (pillai_even_exponents_height_bound hc (dvd_refl 2) (dvd_refl 2) hsum).2
      exact le_trans (by omega : a ^ 2 ≤ (c + 1) ^ 2) (le_max_left _ _)
    · have h5 := quantitative_pillai_of_abc_one_tenth hK hc habc_fn hsol h22
      have h1_le_5 : a ^ x ≤ (a ^ x) ^ 5 := by
        rcases hsol with ⟨ha, _, _, _, _⟩
        calc
          a ^ x = (a ^ x) ^ 1 := (pow_one _).symm
          _ ≤ (a ^ x) ^ 5 := Nat.pow_le_pow_right (Nat.one_le_pow x a (by omega)) (by decide)
      exact le_trans (le_trans h1_le_5 h5) (le_max_right _ _)
  rcases hsol with ⟨ha, hb, hx, hy, hsum⟩
  have hby_le : b ^ y ≤ B := by omega
  have hx_le : x ≤ B := le_trans (Nat.le_of_lt (lt_two_pow_self x))
    (le_trans (Nat.pow_le_pow_left ha x) hax_le)
  have hy_le : y ≤ B := le_trans (Nat.le_of_lt (lt_two_pow_self y))
    (le_trans (Nat.pow_le_pow_left hb y) hby_le)
  have ha_le : a ≤ B := le_trans (by
    calc a = a ^ 1 := (pow_one a).symm
         _ ≤ a ^ x := Nat.pow_le_pow_right (by omega) (by omega)) hax_le
  have hb_le : b ≤ B := le_trans (by
    calc b = b ^ 1 := (pow_one b).symm
         _ ≤ b ^ y := Nat.pow_le_pow_right (by omega) (by omega)) hby_le
  exact ⟨ha_le, hb_le, hx_le, hy_le⟩

/-- **Mohan Nair's (1978) Cube–Square Multiplier Identity**:
For every `b^y + c = a^x` (`a, b ≥ 1`), multiplying by `a^u * b^v` for suitable `u ∈ {0, 2, 4}`
and `v ∈ {0, 3}` produces positive integers `X, Y` satisfying `Y^2 + c * a^u * b^v = X^3`,
`a^x ≤ X^3`, and `c * a^u * b^v ≤ c * a^4 * b^3`. -/
theorem nair_cube_square_identity {c a b x y : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hsum : b ^ y + c = a ^ x) :
    ∃ X Y u v : ℕ, u ≤ 4 ∧ v ≤ 3 ∧ a ^ x ≤ X ^ 3 ∧
      Y ^ 2 + c * a ^ u * b ^ v = X ^ 3 ∧
      c * a ^ u * b ^ v ≤ c * a ^ 4 * b ^ 3 := by
  have hu_ex : ∃ u : ℕ, u ≤ 4 ∧ 2 ∣ u ∧ 3 ∣ (x + u) := by
    by_cases h0 : x % 3 = 0
    · exact ⟨0, by decide, ⟨0, rfl⟩, Nat.dvd_of_mod_eq_zero (by omega)⟩
    · by_cases h1 : x % 3 = 1
      · exact ⟨2, by decide, ⟨1, rfl⟩, Nat.dvd_of_mod_eq_zero (by omega)⟩
      · exact ⟨4, by decide, ⟨2, rfl⟩, Nat.dvd_of_mod_eq_zero (by omega)⟩
  have hv_ex : ∃ v : ℕ, v ≤ 3 ∧ 3 ∣ v ∧ 2 ∣ (y + v) := by
    by_cases h0 : y % 2 = 0
    · exact ⟨0, by decide, ⟨0, rfl⟩, Nat.dvd_of_mod_eq_zero (by omega)⟩
    · exact ⟨3, by decide, ⟨1, rfl⟩, Nat.dvd_of_mod_eq_zero (by omega)⟩
  rcases hu_ex with ⟨u, hu4, h2u, h3xu⟩
  rcases hv_ex with ⟨v, hv3, h3v, h2yv⟩
  set X := a ^ ((x + u) / 3) * b ^ (v / 3)
  set Y := a ^ (u / 2) * b ^ ((y + v) / 2)
  have hX3 : X ^ 3 = a ^ x * (a ^ u * b ^ v) := by
    dsimp [X]
    rw [mul_pow, ← pow_mul, ← pow_mul, Nat.div_mul_cancel h3xu, Nat.div_mul_cancel h3v, pow_add]
    ring
  have hY2 : Y ^ 2 = b ^ y * (a ^ u * b ^ v) := by
    dsimp [Y]
    rw [mul_pow, ← pow_mul, ← pow_mul, Nat.div_mul_cancel h2u, Nat.div_mul_cancel h2yv, pow_add]
    ring
  have hmult_pos : 1 ≤ a ^ u * b ^ v :=
    Nat.mul_le_mul (Nat.one_le_pow u a ha) (Nat.one_le_pow v b hb)
  refine ⟨X, Y, u, v, hu4, hv3, ?_, ?_, ?_⟩
  · rw [hX3]
    exact Nat.le_mul_of_pos_right (a ^ x) hmult_pos
  · rw [hX3, hY2, ← hsum, add_mul]; ring
  · calc
      c * a ^ u * b ^ v = c * (a ^ u * b ^ v) := by ring
      _ ≤ c * (a ^ 4 * b ^ 3) := Nat.mul_le_mul_left c
          (Nat.mul_le_mul (Nat.pow_le_pow_right ha hu4) (Nat.pow_le_pow_right hb hv3))
      _ = c * a ^ 4 * b ^ 3 := by ring

/-- Rational-exponent Weak Hall Conjecture: there exist `E ≥ 1` and `K_H ≥ 1` such that every
`Y^2 < X^3` satisfies `X^3 ≤ K_H * (X^3 - Y^2)^E` (equivalent to `|X^3 - Y^2| ≫ (X^3)^(1/E)`). -/
def WeakHallConjecture : Prop :=
  ∃ E K_H : ℕ, 1 ≤ E ∧ 1 ≤ K_H ∧ ∀ X Y : ℕ,
    Y ^ 2 < X ^ 3 → X ^ 3 ≤ K_H * (X ^ 3 - Y ^ 2) ^ E

/-- **Mohan Nair's High-Exponent Pillai Bound from Weak Hall**:
Under `X^3 ≤ K_H * (X^3 - Y^2)^E`, every Pillai solution `b^y + c = a^x` (`c ≥ 1`) with
`14 * E ≤ x` and `14 * E ≤ y` satisfies `a^x ≤ (K_H * c^E)^2`. -/
theorem nair_pillai_bound_of_weak_hall {E K_H c a b x y : ℕ}
    (_hE : 1 ≤ E) (_hKH : 1 ≤ K_H) (hc : 1 ≤ c)
    (hhall : ∀ X Y : ℕ, Y ^ 2 < X ^ 3 → X ^ 3 ≤ K_H * (X ^ 3 - Y ^ 2) ^ E)
    (hsol : IsPillaiTuple c (a, b, x, y))
    (hxE : 14 * E ≤ x) (hyE : 14 * E ≤ y) :
    a ^ x ≤ (K_H * c ^ E) ^ 2 := by
  rcases hsol with ⟨ha, hb, _, _, hsum⟩
  obtain ⟨X, Y, u, v, _, _, hax_le_X3, hYX_eq, hdiff_le⟩ :=
    nair_cube_square_identity (by omega) (by omega) hsum
  have hdiff_pos : 1 ≤ c * a ^ u * b ^ v :=
    Nat.mul_le_mul (Nat.mul_le_mul hc (Nat.one_le_pow u a (by omega)))
      (Nat.one_le_pow v b (by omega))
  have hY2_lt : Y ^ 2 < X ^ 3 := by omega
  have hsub_eq : X ^ 3 - Y ^ 2 = c * a ^ u * b ^ v := by omega
  have hax_bound : a ^ x ≤ (K_H * c ^ E) * a ^ (4 * E) * b ^ (3 * E) := by
    calc
      a ^ x ≤ X ^ 3 := hax_le_X3
      _ ≤ K_H * (X ^ 3 - Y ^ 2) ^ E := hhall X Y hY2_lt
      _ = K_H * (c * a ^ u * b ^ v) ^ E := by rw [hsub_eq]
      _ ≤ K_H * (c * a ^ 4 * b ^ 3) ^ E :=
          Nat.mul_le_mul_left K_H (Nat.pow_le_pow_left hdiff_le E)
      _ = (K_H * c ^ E) * a ^ (4 * E) * b ^ (3 * E) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring
  set M := K_H * c ^ E
  have hby_le_ax : b ^ y ≤ a ^ x := by omega
  have hexp_nair : 8 * E * x * y + 6 * E * x ^ 2 ≤ x ^ 2 * y := by
    have h14 : 14 * (8 * E * y + 6 * E * x) ≤ 14 * (x * y) := by
      have h1 : 8 * (14 * E) * y ≤ 8 * x * y :=
        Nat.mul_le_mul_right y (Nat.mul_le_mul_left 8 hxE)
      have h2 : 6 * x * (14 * E) ≤ 6 * x * y :=
        Nat.mul_le_mul_left (6 * x) hyE
      calc
        14 * (8 * E * y + 6 * E * x) = 8 * (14 * E) * y + 6 * x * (14 * E) := by ring
        _ ≤ 8 * x * y + 6 * x * y := Nat.add_le_add h1 h2
        _ = 14 * (x * y) := by ring
    have hdiv : 8 * E * y + 6 * E * x ≤ x * y :=
      Nat.le_of_mul_le_mul_left h14 (by decide)
    calc
      8 * E * x * y + 6 * E * x ^ 2 = x * (8 * E * y + 6 * E * x) := by ring
      _ ≤ x * (x * y) := Nat.mul_le_mul_left x hdiv
      _ = x ^ 2 * y := by ring
  have hpow_2xy : a ^ (2 * x ^ 2 * y) ≤ M ^ (2 * x * y) * a ^ (8 * E * x * y + 6 * E * x ^ 2) := by
    have h1 := Nat.pow_le_pow_left hax_bound (2 * x * y)
    calc
      a ^ (2 * x ^ 2 * y) = (a ^ x) ^ (2 * x * y) := by
        rw [← pow_mul]; congr 1; ring
      _ ≤ (M * a ^ (4 * E) * b ^ (3 * E)) ^ (2 * x * y) := h1
      _ = M ^ (2 * x * y) * a ^ (8 * E * x * y) * (b ^ y) ^ (6 * E * x) := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
        ring_nf
      _ ≤ M ^ (2 * x * y) * a ^ (8 * E * x * y) * (a ^ x) ^ (6 * E * x) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hby_le_ax (6 * E * x))
      _ = M ^ (2 * x * y) * a ^ (8 * E * x * y + 6 * E * x ^ 2) := by
        rw [← pow_mul, mul_assoc, ← pow_add]
        congr 2; ring
  have hcancel : a ^ (x ^ 2 * y) ≤ M ^ (2 * x * y) := by
    have hpos_a : 0 < a ^ (8 * E * x * y + 6 * E * x ^ 2) := pow_pos (by omega) _
    refine Nat.le_of_mul_le_mul_right ?_ hpos_a
    calc
      a ^ (x ^ 2 * y) * a ^ (8 * E * x * y + 6 * E * x ^ 2)
          = a ^ (x ^ 2 * y + (8 * E * x * y + 6 * E * x ^ 2)) := (pow_add _ _ _).symm
      _ ≤ a ^ (2 * x ^ 2 * y) := Nat.pow_le_pow_right (by omega) (by
          calc
            x ^ 2 * y + (8 * E * x * y + 6 * E * x ^ 2)
                ≤ x ^ 2 * y + x ^ 2 * y := Nat.add_le_add_left hexp_nair _
            _ = 2 * x ^ 2 * y := by ring)
      _ ≤ M ^ (2 * x * y) * a ^ (8 * E * x * y + 6 * E * x ^ 2) := hpow_2xy
  have hxy_ne : x * y ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  refine (Nat.pow_le_pow_iff_left hxy_ne).mp ?_
  calc
    (a ^ x) ^ (x * y) = a ^ (x ^ 2 * y) := by rw [← pow_mul]; congr 1; ring
    _ ≤ M ^ (2 * x * y) := hcancel
    _ = (M ^ 2) ^ (x * y) := by rw [← pow_mul]; congr 1; ring

/-- **Mohan Nair's Conditional Reduction (`WeakHallConjecture` + Fixed-Single-Exponent Finiteness →
`PillaiTupleConjecture`)**:
Under `WeakHallConjecture`, if for every fixed gap `c ≥ 1` and every fixed exponent `m ≥ 2` both
single-exponent slices `x = m` and `y = m` have finitely many solutions (proved unconditionally by
Schinzel and Tijdeman, *Acta Arith.* 31:199–204, 1976), then `PillaiTupleConjecture` holds. -/
theorem pillaiTupleConjecture_of_weakHall_and_fixedExponentFiniteness
    (hhall : WeakHallConjecture)
    (hfixed_x : ∀ c m : ℕ, 1 ≤ c → 2 ≤ m →
      { t ∈ pillaiTupleSet c | t.2.2.1 = m }.Finite)
    (hfixed_y : ∀ c m : ℕ, 1 ≤ c → 2 ≤ m →
      { t ∈ pillaiTupleSet c | t.2.2.2 = m }.Finite) :
    PillaiTupleConjecture := by
  rcases hhall with ⟨E, K_H, hE, hKH, hhall_fn⟩
  intro c hc
  set B := (K_H * c ^ E) ^ 2
  have hhigh_fin : { t ∈ pillaiTupleSet c | 14 * E ≤ t.2.2.1 ∧ 14 * E ≤ t.2.2.2 }.Finite := by
    refine (finite_quad_box B).subset ?_
    rintro ⟨a, b, x, y⟩ ⟨hsol, hxE, hyE⟩
    have hax_le : a ^ x ≤ B := nair_pillai_bound_of_weak_hall hE hKH hc hhall_fn hsol hxE hyE
    rcases hsol with ⟨ha, hb, hx, hy, hsum⟩
    have hby_le : b ^ y ≤ B := by omega
    have hx_le : x ≤ B := le_trans (Nat.le_of_lt (lt_two_pow_self x))
      (le_trans (Nat.pow_le_pow_left ha x) hax_le)
    have hy_le : y ≤ B := le_trans (Nat.le_of_lt (lt_two_pow_self y))
      (le_trans (Nat.pow_le_pow_left hb y) hby_le)
    have ha_le : a ≤ B := le_trans (by
      calc a = a ^ 1 := (pow_one a).symm
           _ ≤ a ^ x := Nat.pow_le_pow_right (by omega) (by omega)) hax_le
    have hb_le : b ≤ B := le_trans (by
      calc b = b ^ 1 := (pow_one b).symm
           _ ≤ b ^ y := Nat.pow_le_pow_right (by omega) (by omega)) hby_le
    exact ⟨ha_le, hb_le, hx_le, hy_le⟩
  have hrange_fin : { m : ℕ | 2 ≤ m ∧ m < 14 * E }.Finite :=
    (finite_nat_le (14 * E)).subset fun _ h => Nat.le_of_lt h.2
  have hlow_x : (⋃ m ∈ { m : ℕ | 2 ≤ m ∧ m < 14 * E },
      { t ∈ pillaiTupleSet c | t.2.2.1 = m }).Finite :=
    hrange_fin.biUnion fun m hm => hfixed_x c m hc hm.1
  have hlow_y : (⋃ m ∈ { m : ℕ | 2 ≤ m ∧ m < 14 * E },
      { t ∈ pillaiTupleSet c | t.2.2.2 = m }).Finite :=
    hrange_fin.biUnion fun m hm => hfixed_y c m hc hm.1
  refine ((hhigh_fin.union hlow_x).union hlow_y).subset ?_
  rintro ⟨a, b, x, y⟩ hsol
  by_cases hxE : 14 * E ≤ x
  · by_cases hyE : 14 * E ≤ y
    · exact Or.inl (Or.inl ⟨hsol, hxE, hyE⟩)
    · refine Or.inr (Set.mem_iUnion₂.mpr ⟨y, ⟨hsol.2.2.2.1, Nat.lt_of_not_le hyE⟩, hsol, rfl⟩)
  · refine Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨x, ⟨hsol.2.2.1, Nat.lt_of_not_le hxE⟩, hsol, rfl⟩))

end TruthMines.PillaiPerfectPowerGaps
