module

public import TruthMines.Results.SquarefulTriples.RootMass
public import Mathlib.NumberTheory.ZetaValues

/-!
# The coprime part of ζ(2)
-/

open Filter Finset Real Topology

@[expose] public noncomputable section

namespace SquarefulTriples

variable {m p : ℕ}

lemma series_step (hp : p.Prime) (hc : p.Coprime m) :
    series (p*m) = (1-1/(p:ℝ)^2)*series m := by
  let g (n : ℕ) := term m n - term (p*m) n
  have he (n : ℕ) : g (p*n) = 1/(p:ℝ)^2 * term m n := by
    have hn : ¬(p*n).Coprime p := by
      exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,dvd_mul_right _ _,dvd_refl _⟩
    have hm : (p*n).Coprime m ↔ n.Coprime m :=
      Nat.coprime_mul_iff_left.trans (and_iff_right hc)
    have hb : ¬(p*n).Coprime (p*m) := fun h => hn (Nat.coprime_mul_iff_right.mp h).1
    simp only [g,term,hm,hb,ite_false,sub_zero,Nat.cast_mul,mul_pow]
    split <;> simp [div_eq_mul_inv,mul_comm]
  have hi : Function.Injective (fun n : ℕ => p*n) := fun _ _ he => Nat.eq_of_mul_eq_mul_left hp.pos he
  have hs : Function.support g ⊆ Set.range (fun n : ℕ => p*n) := by
    rw [Function.support_subset_iff']
    intro n hn
    have hnd : ¬p ∣ n := fun ⟨k,hk⟩ => hn ⟨k,hk.symm⟩
    have hnp : n.Coprime p := (hp.coprime_iff_not_dvd.mpr hnd).symm
    have hw : n.Coprime (p*m) ↔ n.Coprime m :=
      Nat.coprime_mul_iff_right.trans (and_iff_right hnp)
    simp only [g,term,hw,sub_self]
  have ht : 1/(p:ℝ)^2*series m = series m - series (p*m) := by
    rw [series,← tsum_mul_left]
    calc
      _ = ∑' n : ℕ, g (p*n) := tsum_congr fun n => (he n).symm
      _ = ∑' n, g n := hi.tsum_eq hs
      _ = _ := (term_summable m).tsum_sub (term_summable (p*m))
  linear_combination ht

lemma series_prod {S : Finset ℕ} (h : ∀ p ∈ S, p.Prime) :
    series (∏ p ∈ S, p) = (∏ p ∈ S, (1-1/(p:ℝ)^2)) * (π^2/6) := by
  induction S using Finset.induction_on with
  | empty =>
    simpa [series,term] using hasSum_zeta_two.tsum_eq
  | @insert p S hp ih =>
    have ht (q) (hq : q ∈ S) := h q (mem_insert_of_mem hq)
    have hpr := h p (mem_insert_self _ _)
    have hc : p.Coprime (∏ q ∈ S, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact (Nat.coprime_primes hpr (ht q hq)).mpr (by rintro rfl; contradiction)
    rw [prod_insert hp,prod_insert hp,series_step hpr hc,ih ht,mul_assoc]

theorem series_factors (hm : 0 < m) :
    series m = (∏ p ∈ m.primeFactors, (1-1/(p:ℝ)^2)) * (π^2/6) := by
  rw [← series_prod (fun _ hp => (Nat.mem_primeFactors.mp hp).1)]
  apply tsum_congr
  intro n
  have he : n.Coprime m ↔ n.Coprime (∏ p ∈ m.primeFactors, p) := by
    refine ⟨fun h => h.of_dvd_right (Nat.prod_primeFactors_dvd _),fun h => ?_⟩
    rw [Nat.coprime_prod_right_iff] at h
    exact Nat.coprime_of_dvd fun p hp hn hd =>
      hp.coprime_iff_not_dvd.mp (h p (Nat.mem_primeFactors.mpr ⟨hp,hd,hm.ne'⟩)).symm hn
  simp only [term,he]

end SquarefulTriples
