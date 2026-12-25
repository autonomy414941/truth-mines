module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Data.Nat.Squarefree
public import TruthMines.Core.NumberTheory.Analytic.LargeSieve.Farey

/-!
# Montgomery's arithmetic large sieve

Let `S` be a set of integers in an interval of length `N` that avoids a set `Ω p` of `ω(p)` residue
classes modulo every prime `p ≤ Q`. Then
`|S| * ∑_{q ≤ Q, q squarefree} ∏_{p ∣ q} ω(p) / (p - ω(p)) ≤ N - 1 + Q²`
(`arithmetic_large_sieve`). There is no restriction on the size of `ω(p)`. If `ω(p) = p` for some
`p ≤ Q`, then `S` is empty and the bound is trivial; the factor `ω(p) / (p - ω(p))` is then `0`, by
Lean's convention for division by zero.

The proof bounds the exponential sum of `S` at the reduced fractions `b / q` from below
(`prod_mul_norm_sum_sq_le_sum_coprime`): Parseval and Cauchy–Schwarz for prime `q`, and the
Chinese remainder theorem for points of finite order on the circle in general.

## References

* H. L. Montgomery, *A note on the large sieve*, J. London Math. Soc. 43 (1968).
* H. L. Montgomery, R. C. Vaughan, *The large sieve*, Mathematika 20 (1973).
* H. Iwaniec, E. Kowalski, *Analytic Number Theory*, Theorem 7.14 and Lemma 7.15.
-/

@[expose] public section

open Finset ComplexConjugate

namespace TruthMines.Core.NumberTheory.Analytic.LargeSieve

/-- One prime: residue classes omitted modulo `p` force the sum at the nontrivial fractions. -/
private lemma div_mul_norm_sum_sq_le_sum_erase {p : ℕ} [Fact p.Prime] (S : Finset ℤ) (c : ℤ → ℂ)
    (Ω : Finset (ZMod p))
    (hS : ∀ n ∈ S, (n : ZMod p) ∉ Ω) :
    (#Ω : ℝ) / (p - #Ω) * ‖∑ n ∈ S, c n‖ ^ 2 ≤
      ∑ a ∈ univ.erase (0 : ZMod p), ‖∑ n ∈ S, c n * ZMod.stdAddChar ((n : ZMod p) * a)‖ ^ 2 := by
  classical
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set Z : ZMod p → ℂ := fun h => ∑ n ∈ S.filter (fun n : ℤ => (n : ZMod p) = h), c n with hZ
  have hZ1 : ∑ h, Z h = ∑ n ∈ S, c n := by
    simp only [hZ]
    exact sum_fiberwise S (fun n : ℤ => (n : ZMod p)) c
  have hZ0 : ∑ h ∈ Ωᶜ, Z h = ∑ n ∈ S, c n := by
    rw [← hZ1]
    refine sum_subset (subset_univ _) fun h _ hh => ?_
    refine sum_eq_zero fun n hn => ?_
    rw [mem_filter] at hn
    rw [mem_compl, not_not] at hh
    exact absurd (hn.2 ▸ hh) (hS n hn.1)
  have hF (a : ZMod p) : ∑ n ∈ S, c n * ZMod.stdAddChar ((n : ZMod p) * a) =
      ∑ h, Z h * ZMod.stdAddChar (h * a) := by
    rw [← sum_fiberwise S (fun n : ℤ => (n : ZMod p))]
    refine sum_congr rfl fun h _ => ?_
    rw [hZ, sum_mul]
    exact sum_congr rfl fun n hn => by rw [(mem_filter.1 hn).2]
  have parseval : ∑ a : ZMod p, ‖∑ h, Z h * ZMod.stdAddChar (h * a)‖ ^ 2 =
      p * ∑ h, ‖Z h‖ ^ 2 := by
    have : ((∑ a : ZMod p, ‖∑ h, Z h * ZMod.stdAddChar (h * a)‖ ^ 2 : ℝ) : ℂ) =
        ((p * ∑ h, ‖Z h‖ ^ 2 : ℝ) : ℂ) := by
      calc _ = ∑ a : ZMod p, ∑ h, ∑ k, Z h * conj (Z k) * ZMod.stdAddChar (a * (h - k)) := by
            push_cast
            refine sum_congr rfl fun a _ => ?_
            rw [← Complex.mul_conj', map_sum, sum_mul_sum]
            refine sum_congr rfl fun h _ => sum_congr rfl fun k _ => ?_
            rw [map_mul (starRingEnd ℂ), ← AddChar.map_neg_eq_conj, mul_sub, sub_eq_add_neg,
              AddChar.map_add_eq_mul, mul_comm a h, mul_comm a k]
            ring
        _ = ∑ h, ∑ k, Z h * conj (Z k) * ∑ a : ZMod p, ZMod.stdAddChar (a * (h - k)) := by
            rw [sum_comm]
            refine sum_congr rfl fun h _ => ?_
            rw [sum_comm]
            exact sum_congr rfl fun k _ => by rw [mul_sum]
        _ = ∑ h, (p : ℂ) * ((‖Z h‖ ^ 2 : ℝ) : ℂ) := by
            refine sum_congr rfl fun h _ => ?_
            simp only [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), sub_eq_zero,
              ZMod.card]
            rw [sum_eq_single h (fun b _ hb => by simp [hb.symm]) (by simp)]
            rw [Complex.mul_conj']
            simp [mul_comm]
        _ = _ := by push_cast; rw [mul_sum]
    exact_mod_cast this
  have hsplit : ‖∑ n ∈ S, c n‖ ^ 2 +
      ∑ a ∈ univ.erase (0 : ZMod p), ‖∑ n ∈ S, c n * ZMod.stdAddChar ((n : ZMod p) * a)‖ ^ 2 =
      p * ∑ h, ‖Z h‖ ^ 2 := by
    rw [← parseval, ← add_sum_erase _ _ (mem_univ (0 : ZMod p))]
    simp only [← hF, mul_zero, AddChar.map_zero_eq_one, mul_one, hZ1]
  have hcard : (#Ωᶜ : ℝ) = p - #Ω := by
    rw [card_compl, ZMod.card, Nat.cast_sub (by simpa [ZMod.card] using card_le_univ Ω)]
  have hCS : ‖∑ n ∈ S, c n‖ ^ 2 ≤ (p - #Ω) * ∑ h, ‖Z h‖ ^ 2 := by
    rw [← hZ0, ← hcard]
    calc ‖∑ h ∈ Ωᶜ, Z h‖ ^ 2 ≤ (∑ h ∈ Ωᶜ, ‖Z h‖) ^ 2 := by gcongr; exact norm_sum_le _ _
      _ ≤ #Ωᶜ * ∑ h ∈ Ωᶜ, ‖Z h‖ ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ _ := by
          gcongr
          exact subset_univ _
  rcases (hcard ▸ Nat.cast_nonneg _ : (0 : ℝ) ≤ p - #Ω).eq_or_lt with h0 | h0
  · rw [← h0, div_zero, zero_mul]
    positivity
  · have h2 : (#Ω : ℝ) / (p - #Ω) * ‖∑ n ∈ S, c n‖ ^ 2 =
        p * (‖∑ n ∈ S, c n‖ ^ 2 / (p - #Ω)) - ‖∑ n ∈ S, c n‖ ^ 2 := by
      field_simp
      ring
    have h3 : ‖∑ n ∈ S, c n‖ ^ 2 / (p - #Ω) ≤ ∑ h, ‖Z h‖ ^ 2 := by
      rw [div_le_iff₀ h0]; linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hp.le
    linarith

private lemma fourier_add_apply (k : ℤ) (x y : UnitAddCircle) :
    (fourier k (x + y) : ℂ) = fourier k x * fourier k y := by
  rw [fourier_apply, fourier_apply, fourier_apply, smul_add, AddCircle.toCircle_add,
    Circle.coe_mul]

/-- The points of exact order `q` on the circle, listed as reduced fractions. -/
private noncomputable def primitivePoints (q : ℕ) : Finset UnitAddCircle :=
  ((range q).filter fun b => b.Coprime q).image fun b : ℕ => ((b / q : ℝ) : UnitAddCircle)

private lemma mem_primitivePoints {q : ℕ} (hq : 0 < q) {x : UnitAddCircle} :
    x ∈ primitivePoints q ↔ addOrderOf x = q := by
  rw [primitivePoints, mem_image, AddCircle.addOrderOf_eq_pos_iff hq]
  simp only [mem_filter, mem_range, mul_one, Nat.Coprime, and_assoc]

private lemma injOn_fraction (q : ℕ) :
    Set.InjOn (fun b : ℕ => ((b / q : ℝ) : UnitAddCircle))
      ((range q).filter fun b => b.Coprime q) := by
  intro b hb c hc hbc
  simp only [coe_filter, mem_range, Set.mem_ofPred] at hb hc
  have hq : (0 : ℝ) < q := by exact_mod_cast (Nat.zero_le b).trans_lt hb.1
  have hmem {d : ℕ} (hd : d < q) : (d / q : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1) :=
    ⟨by positivity, by rw [zero_add, div_lt_one hq]; exact_mod_cast hd⟩
  have := (AddCircle.coe_eq_coe_iff_of_mem_Ico (hmem hb.1) (hmem hc.1)).1 hbc
  field_simp at this
  exact_mod_cast this

private lemma sum_primitivePoints {E : Type*} [AddCommMonoid E] (q : ℕ) (G : UnitAddCircle → E) :
    ∑ x ∈ primitivePoints q, G x =
      ∑ b ∈ range q with b.Coprime q, G ((b / q : ℝ) : UnitAddCircle) :=
  sum_image (injOn_fraction q)

private lemma card_primitivePoints (q : ℕ) : #(primitivePoints q) = q.totient := by
  rw [primitivePoints, card_image_of_injOn (injOn_fraction q), Nat.totient]
  simp only [Nat.coprime_comm]

/-- The Chinese remainder theorem for points of exact order `m * n`. -/
private lemma sum_primitivePoints_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : m.Coprime n)
    (G : UnitAddCircle → ℝ) :
    ∑ x ∈ primitivePoints (m * n), G x =
      ∑ x ∈ primitivePoints m, ∑ y ∈ primitivePoints n, G (x + y) := by
  classical
  have hinj : Set.InjOn (fun z : UnitAddCircle × UnitAddCircle => z.1 + z.2)
      (primitivePoints m ×ˢ primitivePoints n : Finset _) := by
    rintro ⟨x, y⟩ hxy ⟨x', y'⟩ hxy' h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_primitivePoints hm,
      mem_primitivePoints hn] at hxy hxy' h
    have h1 : x - x' = y' - y := by
      rw [sub_eq_sub_iff_add_eq_add, h, add_comm]
    have h2 : m • (x - x') = 0 := by
      rw [nsmul_sub, ← hxy.1, addOrderOf_nsmul_eq_zero, hxy.1, ← hxy'.1, addOrderOf_nsmul_eq_zero,
        sub_zero]
    have h3 : n • (x - x') = 0 := by
      rw [h1, nsmul_sub, ← hxy.2, addOrderOf_nsmul_eq_zero, hxy.2, ← hxy'.2,
        addOrderOf_nsmul_eq_zero, sub_zero]
    have h4 : addOrderOf (x - x') = 1 := Nat.eq_one_of_dvd_coprimes hmn
      (addOrderOf_dvd_of_nsmul_eq_zero h2) (addOrderOf_dvd_of_nsmul_eq_zero h3)
    have h5 : x - x' = 0 := AddMonoid.addOrderOf_eq_one_iff.1 h4
    have h6 : y' - y = 0 := h1 ▸ h5
    rw [sub_eq_zero.1 h5, sub_eq_zero.1 h6]
  have himage : (primitivePoints m ×ˢ primitivePoints n).image (fun z => z.1 + z.2) =
      primitivePoints (m * n) := by
    refine eq_of_subset_of_card_le (fun z hz => ?_) ?_
    · obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.1 hz
      rw [mem_product, mem_primitivePoints hm, mem_primitivePoints hn] at hxy
      rw [mem_primitivePoints (Nat.mul_pos hm hn)]
      simp only at hxy ⊢
      rw [(AddCommute.all x y).addOrderOf_add_eq_mul_addOrderOf_of_coprime
        (by rw [hxy.1, hxy.2]; exact hmn), hxy.1, hxy.2]
    · rw [card_image_of_injOn hinj, card_product]
      simp only [card_primitivePoints]
      rw [Nat.totient_mul hmn]
  rw [← himage, sum_image hinj, sum_product]

/-- Montgomery's lemma for a prime denominator, over points of exact order `p`. -/
private lemma div_mul_norm_sum_sq_le_sum_primitivePoints {p : ℕ} (hp : p.Prime) (S : Finset ℤ)
    (c : ℤ → ℂ) {Ω : Finset (ZMod p)} (hS : ∀ n ∈ S, (n : ZMod p) ∉ Ω) :
    (#Ω : ℝ) / (p - #Ω) * ‖∑ n ∈ S, c n‖ ^ 2 ≤
      ∑ x ∈ primitivePoints p, ‖∑ n ∈ S, c n * fourier n x‖ ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [sum_primitivePoints, ← sum_units_eq_sum_coprime]
  refine (div_mul_norm_sum_sq_le_sum_erase S c Ω hS).trans_eq ?_
  symm
  exact sum_nbij (fun a : (ZMod p)ˣ => (a : ZMod p)) (fun a _ => by simp)
    Units.val_injective.injOn (fun a ha => ⟨Units.mk0 a (by simpa using ha), by simp, rfl⟩)
    fun _ _ => rfl

/-- **Montgomery's lemma.** If the integers in `S` avoid the residue classes `Ω p` for each prime
`p ∣ q`, with `q` squarefree, then the sum of `|∑_{n ∈ S} c n e(b n / q)|²` over the reduced
fractions `b / q` is at least `∏_{p ∣ q} ω(p) / (p - ω(p))` times `|∑_{n ∈ S} c n|²`. -/
theorem prod_mul_norm_sum_sq_le_sum_coprime (S : Finset ℤ) (Ω : (p : ℕ) → Finset (ZMod p))
    {q : ℕ} (hq : Squarefree q)
    (hΩ : ∀ p ∈ q.primeFactors, ∀ n ∈ S, (n : ZMod p) ∉ Ω p) (c : ℤ → ℂ) :
    (∏ p ∈ q.primeFactors, (#(Ω p) : ℝ) / (p - #(Ω p))) * ‖∑ n ∈ S, c n‖ ^ 2 ≤
      ∑ b ∈ range q with b.Coprime q,
        ‖∑ n ∈ S, c n * fourier n ((b / q : ℝ) : UnitAddCircle)‖ ^ 2 := by
  rw [← sum_primitivePoints q fun x => ‖∑ n ∈ S, c n * fourier n x‖ ^ 2]
  induction q using Nat.recOnPrimeCoprime generalizing c with
  | zero => exact absurd hq not_squarefree_zero
  | prime_pow p k hp =>
    obtain rfl | rfl : k = 0 ∨ k = 1 := by
      have := hq
      rcases k with _ | _ | k
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd ((Nat.squarefree_pow_iff hp.ne_one (by omega)).1 hq).2 (by omega)
    · rw [pow_zero, Nat.primeFactors_one, prod_empty, one_mul, sum_primitivePoints]
      have : (range 1).filter (fun b => b.Coprime 1) = {0} := by decide
      rw [this, sum_singleton]
      simp
    · rw [pow_one] at hΩ ⊢
      rw [hp.primeFactors] at hΩ ⊢
      rw [prod_singleton]
      exact div_mul_norm_sum_sq_le_sum_primitivePoints hp S c (hΩ p (mem_singleton_self p))
  | coprime m n hm hn hmn ihm ihn =>
    have hm' := hq.of_mul_left
    have hn' := hq.of_mul_right
    rw [hmn.primeFactors_mul] at hΩ
    have hbn (x : UnitAddCircle) := ihn hn' (fun p hp => hΩ p (mem_union_right _ hp))
      fun k => c k * fourier k x
    have hbm := ihm hm' (fun p hp => hΩ p (mem_union_left _ hp)) c
    have hnonneg : 0 ≤ ∏ p ∈ n.primeFactors, (#(Ω p) : ℝ) / (p - #(Ω p)) := by
      refine prod_nonneg fun p hp => div_nonneg (by positivity) ?_
      have : NeZero p := ⟨(Nat.prime_of_mem_primeFactors hp).ne_zero⟩
      have := card_le_univ (Ω p)
      rw [ZMod.card] at this
      rw [sub_nonneg]
      exact_mod_cast this
    rw [hmn.primeFactors_mul, prod_union hmn.disjoint_primeFactors,
      sum_primitivePoints_mul (by omega) (by omega) hmn]
    rw [mul_comm (∏ p ∈ m.primeFactors, _), mul_assoc]
    refine (mul_le_mul_of_nonneg_left hbm hnonneg).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun x _ => (hbn x).trans_eq ?_
    refine sum_congr rfl fun y _ => ?_
    congr 2
    refine sum_congr rfl fun k _ => ?_
    rw [mul_assoc, ← fourier_add_apply]

/-- **Montgomery's arithmetic large sieve.** A set of integers in an interval of length `N` that
avoids the residue classes `Ω p` modulo every prime `p ≤ Q` satisfies
`|S| * ∑_{q ≤ Q}^♭ ∏_{p ∣ q} ω(p) / (p - ω(p)) ≤ N - 1 + Q²`, the sum being over squarefree `q`. -/
theorem arithmetic_large_sieve {Q : ℕ} (hQ : 1 ≤ Q) (M : ℤ) (N : ℕ) {S : Finset ℤ}
    (hS : S ⊆ Ioc M (M + N)) (Ω : (p : ℕ) → Finset (ZMod p))
    (hΩ : ∀ p, p.Prime → p ≤ Q → ∀ n ∈ S, (n : ZMod p) ∉ Ω p) :
    (#S : ℝ) * ∑ q ∈ Icc 1 Q with Squarefree q,
        ∏ p ∈ q.primeFactors, (#(Ω p) : ℝ) / (p - #(Ω p)) ≤ N - 1 + (Q : ℝ) ^ 2 := by
  obtain rfl | hne := S.eq_empty_or_nonempty
  · have : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    simp only [card_empty, Nat.cast_zero, zero_mul]
    nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hcard : (0 : ℝ) < #S := by exact_mod_cast hne.card_pos
  have hsum (g : ℤ → ℂ) :
      ∑ n ∈ Ioc M (M + N), (if n ∈ S then (1 : ℂ) else 0) * g n = ∑ n ∈ S, 1 * g n := by
    simp only [ite_mul, zero_mul]
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 hS]
  have hnorm : ∑ n ∈ Ioc M (M + N), ‖(if n ∈ S then (1 : ℂ) else 0)‖ ^ 2 = #S := by
    simp only [apply_ite norm, norm_one, norm_zero, ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 hS]
    simp
  have hfarey := farey_large_sieve Q M N fun n => if n ∈ S then 1 else 0
  simp only [hsum, hnorm] at hfarey
  have hlower : (∑ q ∈ Icc 1 Q with Squarefree q,
      ∏ p ∈ q.primeFactors, (#(Ω p) : ℝ) / (p - #(Ω p))) * (#S : ℝ) ^ 2 ≤
      ∑ q ∈ Icc 1 Q, ∑ b ∈ range q with b.Coprime q,
        ‖∑ n ∈ S, 1 * fourier n ((b / q : ℝ) : UnitAddCircle)‖ ^ 2 := by
    rw [sum_mul]
    refine (sum_le_sum fun q hq => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity)
    rw [mem_filter, mem_Icc] at hq
    have := prod_mul_norm_sum_sq_le_sum_coprime S Ω hq.2 (fun p hp => hΩ p
      (Nat.prime_of_mem_primeFactors hp) ((Nat.le_of_mem_primeFactors hp).trans hq.1.2))
      fun _ => 1
    simpa using this
  refine le_of_mul_le_mul_right ?_ hcard
  linarith

end TruthMines.Core.NumberTheory.Analytic.LargeSieve
