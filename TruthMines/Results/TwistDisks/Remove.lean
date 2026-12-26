module

public import TruthMines.Results.TwistDisks.Divisors

@[expose] public noncomputable section

namespace TruthMines.Results.TwistDisks

open HybridDensity Complex Finset MeasureTheory
open scoped Classical

/-! # Removing the primes of an arbitrary integer

The inverse polynomial at a prime has degree at most three. Hence only
divisors of the cube of the cofactor are needed in the expansion.
-/

open ArithmeticFunction

variable {F : Family 3}

def localInverse (r : ℕ) (b : ArithmeticFunction ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n ∣ r^3 then b n else 0, by simp⟩

theorem local_apply (r n : ℕ) (b : ArithmeticFunction ℂ) :
    localInverse r b n = if n ∣ r^3 then b n else 0 := rfl

private theorem local_mult {b : ArithmeticFunction ℂ} (hb : b.IsMultiplicative) (r : ℕ) :
    (localInverse r b).IsMultiplicative := by
  refine ⟨by simp [localInverse,hb.1],fun {m n} h => ?_⟩
  have he : m*n ∣ r^3 ↔ m ∣ r^3 ∧ n ∣ r^3 :=
    ⟨fun hh => ⟨dvd_of_mul_right_dvd hh,dvd_of_mul_left_dvd hh⟩,
      fun hh => h.mul_dvd_of_dvd_of_dvd hh.1 hh.2⟩
  simp only [local_apply,he,hb.2 h]
  split_ifs <;> grind

private theorem sift_mult {a : ArithmeticFunction ℂ} (ha : a.IsMultiplicative) (r : ℕ) :
    (sift r a).IsMultiplicative := by
  refine ⟨by simp [sift_apply,ha.1],fun {m n} h => ?_⟩
  simp only [sift_apply,Nat.coprime_mul_iff_right,ha.2 h]
  split_ifs <;> grind

private theorem restrict_product {a b c : ArithmeticFunction ℂ} {p k : ℕ} (hp : p.Prime)
    (h : ∀ i : ℕ, b (p^i) = c (p^i)) :
    (b*a) (p^k) = (c*a) (p^k) := by
  rw [mul_apply,mul_apply,Nat.sum_divisorsAntidiagonal (fun x y => b x * a y),
    Nat.sum_divisorsAntidiagonal (fun x y => c x * a y),
    Nat.sum_divisors_prime_pow hp,Nat.sum_divisors_prime_pow hp]
  exact sum_congr rfl fun i _ => by rw [h]

theorem sifted (hf : F.Admissible) (r : ℕ) :
    sift r F.a = localInverse r F.b * F.a := by
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _ (sift_mult hf.mult r) _
    ((local_mult hf.invMult r).mul hf.mult)).mpr
  intro p k hp
  by_cases h : p ∣ r
  · have he (i : ℕ) : localInverse r F.b (p^i) = F.b (p^i) := by
      rcases le_or_gt i 3 with hi|hi
      · simp [localInverse,(Nat.pow_dvd_pow p hi).trans (pow_dvd_pow_of_dvd h _)]
      simp [localInverse,hf.localDegree p hp i hi]
    rw [restrict_product hp he,mul_comm,hf.inverse]
    rcases eq_or_ne k 0 with rfl | hk
    · simp [sift_apply,hf.mult.1]
    have hn : ¬r.Coprime (p^k) := fun hh => hp.coprime_iff_not_dvd.mp
      ((Nat.coprime_pow_right_iff (Nat.pos_of_ne_zero hk) _ _).mp hh).symm h
    simp [sift_apply,one_apply,hp.ne_one,hk,hn]
  have he (i : ℕ) : localInverse r F.b (p^i) = (1 : ArithmeticFunction ℂ) (p^i) := by
    rcases eq_or_ne i 0 with rfl|hi
    · simp [localInverse,hf.invMult.1]
    have hn : ¬p^i ∣ r^3 := fun hd => h (hp.dvd_of_dvd_pow (Nat.dvd_of_pow_dvd
      (Nat.pos_of_ne_zero hi) hd))
    simp [localInverse,hn,one_apply,hp.ne_one,hi]
  rw [restrict_product hp he,one_mul,sift_apply]
  exact ite_eq_left ((hp.coprime_iff_not_dvd.mpr h).symm.pow_right k)

theorem sift_sum (hf : F.Admissible) {r : ℕ} (hr : 0 < r) (X : ℕ) (g : ℕ → ℂ) :
    (∑ n ∈ Icc 1 X, sift r F.a n * g n) =
      ∑ e ∈ (r^3).divisors, F.b e * ∑ n ∈ Icc 1 (X/e), F.a n * g (e*n) := by
  rw [sifted hf]
  have he (n : ℕ) :
      (localInverse r F.b * F.a) n * g n =
        ∑ p ∈ n.divisorsAntidiagonal, localInverse r F.b p.1 * F.a p.2 * g (p.1*p.2) := by
    rw [mul_apply,sum_mul]
    exact sum_congr rfl fun p hp => by rw [(Nat.mem_divisorsAntidiagonal.mp hp).1]
  simp_rw [he]
  rw [sum_pairs _ (fun e n => localInverse r F.b e * F.a n * g (e*n))]
  let f (e : ℕ) := F.b e * ∑ n ∈ Icc 1 (X/e), F.a n * g (e*n)
  have hs : ((Icc 1 X).filter (fun e => e ∣ r^3)) ⊆ (r^3).divisors :=
    fun e h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2,by positivity⟩
  refine Eq.trans (b := ∑ e ∈ (Icc 1 X).filter (fun e => e ∣ r^3), f e) ?_
    (sum_subset hs ?_)
  · rw [sum_filter]
    refine sum_congr rfl fun e _ => ?_
    by_cases h : e ∣ r^3 <;> simp [localInverse,h,f,mul_sum,mul_assoc]
  intro e he hn
  have hX : X < e := lt_of_not_ge fun h => hn (mem_filter.mpr
    ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors he,h⟩,Nat.dvd_of_mem_divisors he⟩)
  simp [f,Nat.div_eq_of_lt hX]

end TruthMines.Results.TwistDisks
