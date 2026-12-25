module

public import TruthMines.Results.AbcDensity.Weight

/-!
# Reading a prescribed power from the output

For each chosen prime p put one additional copy of p in the modulus.
The quotient must avoid p for chosen primes and p² throughout the pool.
Subtracting one from each output valuation, with truncation at zero,
then recovers the original weight integer exactly.
-/

@[expose] public section

open Filter Real Finset TruthMines.Core.NumberTheory

noncomputable section

namespace TruthMines.Results.AbcDensity

variable {P : Finset ℕ} {p q r w v d e m : ℕ} {t : Finset Pair} {Y : ℝ}

lemma rad_pos (w : ℕ) : 0 < ABC.radical w := by rw [ABC.radical_eq]; exact Nat.radical_pos _

lemma rad_factors (w p : ℕ) :
    (ABC.radical w).factorization p = if p ∈ w.primeFactors then 1 else 0 := by
  rw [ABC.radical,Nat.factorization_prod (by
    intro q hq; exact (Nat.prime_of_mem_primeFactors hq).ne_zero),Finsupp.finsetSum_apply]
  calc
    _ = ∑ q ∈ w.primeFactors, if q = p then (1:ℕ) else 0 := by
      apply sum_congr rfl
      intro q hq
      simp only [id,(Nat.prime_of_mem_primeFactors hq).factorization,Finsupp.single_apply]
    _ = _ := sum_ite_eq' ..

lemma supported.outside (h : supported P w) (hp : p ∉ P) : w.factorization p = 0 := by
  by_cases h' : p.Prime
  · exact Nat.factorization_eq_zero_of_not_dvd (fun hd =>
      hp (h.2 (Nat.mem_primeFactors.mpr ⟨h',hd,h.1.ne'⟩)))
  · exact Nat.factorization_eq_zero_of_not_prime w h'

def Decodes (P : Finset ℕ) (w m : ℕ) : Prop :=
  supported P w ∧ ∀ p ∈ P, m.factorization p - 1 = w.factorization p

lemma Decodes.unique (h : Decodes P w m) (h' : Decodes P v m) : w = v := by
  apply Nat.eq_of_factorization_eq h.1.1.ne' h'.1.1.ne'
  intro p
  by_cases hp : p ∈ P
  · exact (h.2 p hp).symm.trans (h'.2 p hp)
  · rw [h.1.outside hp,h'.1.outside hp]

/-- The extra prime q is outside the pool. Its power scales the
divisibility constraint to the desired size. -/
structure Prescription (P : Finset ℕ) (q w : ℕ) (Y : ℝ) (d : ℕ) : Prop where
  pos : 0 < d
  support : supported P w
  fresh : q ∉ P
  factors : d.primeFactors = insert q w.primeFactors
  exponent : ∀ p ∈ P, d.factorization p =
    w.factorization p + if p ∈ w.primeFactors then 1 else 0
  radical : ABC.radical d = q * ABC.radical w
  lower : (ABC.radical d:ℝ) * Y < d
  upper : (d:ℝ) ≤ (q:ℝ)^2 * Y * ABC.radical w

theorem prescribe (hq : q.Prime) (hf : q ∉ P) (hs : supported P w) (hw : (w:ℝ) ≤ Y) :
    ∃ d : ℕ, Prescription P q w Y d := by
  have hw₀ := hs.1
  have hq₀ := hq.pos
  have hw' : (0:ℝ) < w := by positivity
  have hr := rad_pos w
  have hq' : (1:ℝ) < q := by exact_mod_cast hq.one_lt
  have hp := zero_lt_one.trans hq'
  have hy : 1 ≤ q * Y / w := (le_div_iff₀ hw').mpr
    (by rw [one_mul]; exact hw.trans (le_mul_of_one_le_left (hw'.le.trans hw) hq'.le))
  obtain ⟨j,h₁,h₂⟩ := exists_nat_pow_near hy hq'
  let d := q^(j+1)*w*ABC.radical w
  have hd : 0 < d := Nat.mul_pos (Nat.mul_pos (pow_pos hq.pos _) hw₀) hr
  have hi : d.primeFactors = insert q w.primeFactors := by
    unfold d
    rw [Nat.primeFactors_mul (by positivity) hr.ne',
      Nat.primeFactors_mul (pow_ne_zero _ hq.ne_zero) hw₀.ne',
      Nat.primeFactors_pow _ (by omega), hq.primeFactors, ABC.radical_eq,Nat.primeFactors_radical]
    simp
  have he : ABC.radical d = q * ABC.radical w := by
    rw [ABC.radical,hi,prod_insert (fun h => hf (hs.2 h))]
    rfl
  refine ⟨d,hd,hs,hf,hi,?_,he,?_,?_⟩
  · intro p h
    have hn : q ≠ p := fun e => hf (e ▸ h)
    unfold d
    rw [Nat.factorization_mul (by positivity) hr.ne',
      Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) hw₀.ne', hq.factorization_pow,
      Finsupp.add_apply,Finsupp.add_apply,Finsupp.single_apply,ite_eq_right hn,zero_add,rad_factors]
  · have hh := (div_lt_iff₀ hw').mp h₂
    rw [he,Nat.cast_mul]
    unfold d
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow]
    linarith only [mul_lt_mul_of_pos_right hh (show (0:ℝ) < ABC.radical w by positivity)]
  · have hh := (le_div_iff₀ hw').mp h₁
    unfold d
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,pow_succ]
    linarith only [mul_le_mul_of_nonneg_right hh
      (show (0:ℝ) ≤ q * (ABC.radical w:ℝ) by positivity)]

lemma Prescription.coprime {Z : ℝ} (hd : Prescription P q w Y d)
    (he : Prescription P r v Z e) (hne : q ≠ r) (hs : Disjoint w.primeFactors v.primeFactors) :
    Nat.Coprime d e := by
  apply Nat.coprime_of_dvd
  intro p hp hx hy
  have h₁ := Nat.mem_primeFactors.mpr ⟨hp,hx,hd.pos.ne'⟩
  have h₂ := Nat.mem_primeFactors.mpr ⟨hp,hy,he.pos.ne'⟩
  rw [hd.factors,mem_insert] at h₁
  rw [he.factors,mem_insert] at h₂
  rcases h₁ with rfl | hw
  · exact h₂.elim hne (fun hv => hd.fresh (he.support.2 hv))
  · rcases h₂ with rfl | hv
    · exact he.fresh (hd.support.2 hw)
    · exact disjoint_left.mp hs hw hv

lemma Prescription.decode (hd : Prescription P q w Y d) (hp : ∀ p ∈ P, p.Prime)
    (hc : ∀ p ∈ w.primeFactors, (p,1) ∈ t) (ht : ∀ p ∈ P, (p,2) ∈ t)
    (hm : 0 < m) (hf : fits d t m) : Decodes P w m := by
  obtain ⟨u,rfl,hu⟩ := hf
  have hu₀ := right_ne_zero_of_mul hm.ne'
  refine ⟨hd.support,?_⟩
  intro p h
  rw [Nat.factorization_mul hd.pos.ne' hu₀,Finsupp.add_apply,hd.exponent p h]
  split
  next h' =>
    have hn : ¬ p ∣ u := by simpa using hu (p,1) (hc p h')
    rw [Nat.factorization_eq_zero_of_not_dvd hn]
    omega
  next h' =>
    have hn : ¬ p^2 ∣ u := hu (p,2) (ht p h)
    rw [(hp p h).pow_dvd_iff_le_factorization hu₀] at hn
    have hz : w.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd
      (fun hw => h' (Nat.mem_primeFactors.mpr ⟨hp p h,hw,hd.support.1.ne'⟩))
    omega

end TruthMines.Results.AbcDensity
