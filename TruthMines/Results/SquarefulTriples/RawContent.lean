module

public import TruthMines.Results.SquarefulTriples.CubicModel
public import TruthMines.Results.SquarefulTriples.Radical

/-!
# Square content of integral points on diagonal conics

A positive integral solution has square common content in its three summands.
In particular, its primitive reduction remembers the original squarefree labels,
even when the solution fails the coprimality conditions at bad primes.
-/

open TruthMines.Core.NumberTheory ABC.Effective TruthMines.Core.NumberTheory.AbcCounting

@[expose] public noncomputable section

namespace SquarefulTriples

lemma divide_pair {A B : ℕ} (hA : 0 < A) (hB : 0 < B) :
    ∃ (g : ℕ) (t : RawTriple), 0 < g ∧ Admissible t ∧
      g*t.1 = A ∧ g*t.2.1 = B ∧ g*t.2.2 = A+B := by
  let g := A.gcd B
  have hg : 0 < g := Nat.gcd_pos_of_pos_left B hA
  obtain ⟨a,ha⟩ : g ∣ A := Nat.gcd_dvd_left _ _
  obtain ⟨b,hb⟩ : g ∣ B := Nat.gcd_dvd_right _ _
  have hab : a.Coprime b := by
    change a.gcd b = 1
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [← Nat.gcd_mul_left,← ha,← hb,mul_one]
  rw [ha] at hA
  rw [hb] at hB
  exact ⟨g,(a,b,a+b),hg,⟨Nat.pos_of_mul_pos_left hA,Nat.pos_of_mul_pos_left hB,
    rfl,hab⟩,ha.symm,hb.symm,by change g*(a+b) = _; rw [mul_add,← ha,← hb]⟩

private lemma content_prime {p d x g n : ℕ} (hg : 0 < g) (hn : 0 < n)
    (hd : 0 < d) (hx : 0 < x) (h : g*n = d^3*x^2)
    (hp : Nat.Prime p) (hpg : p ∣ part g) (hpn : ¬ p ∣ n) : p ∣ d := by
  by_contra hpd
  have hs := hp.factorization_pos_of_dvd (part_pos g).ne' hpg
  have hu := (part_squarefree g).natFactorization_le_one p
  have hv := congrArg (fun m => Nat.factorization m p) h
  simp only [Nat.factorization_mul hg.ne' hn.ne',
    Nat.factorization_mul (pow_ne_zero _ hd.ne') (pow_ne_zero _ hx.ne'),
    Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,
    Nat.factorization_eq_zero_of_not_dvd hpn,Nat.factorization_eq_zero_of_not_dvd hpd] at hv
  have hw := congrArg (fun m => Nat.factorization m p) (split g)
  simp only [Nat.factorization_mul (part_pos g).ne' (pow_ne_zero _ (root_pos hg).ne'),
    Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at hw
  omega

lemma Form.square_content {f : Form} (hf : f.Coprime) {g x y z : ℕ} {t : RawTriple}
    (hg : 0 < g) (ht : Admissible t) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (ha : g*t.1 = f.a^3*x^2) (hb : g*t.2.1 = f.b^3*y^2)
    (hc : g*t.2.2 = f.c^3*z^2) : (root g)^2 = g := by
  suffices h : part g = 1 by simpa only [h,one_mul] using split g
  by_contra h
  obtain ⟨p,hp,hpg⟩ := Nat.exists_prime_and_dvd h
  have hpa := content_prime hg ht.1 f.ha hx ha hp hpg
  have hpb := content_prime hg ht.2.1 f.hb hy hb hp hpg
  have hpc := content_prime hg (sum_pos ht) f.hc hz hc hp hpg
  have hab := ht.2.2.2
  have hac : t.1.Coprime t.2.2 := by rw [← ht.2.2.1,Nat.coprime_self_add_right]; exact hab
  have hbc : t.2.1.Coprime t.2.2 := by
    rw [← ht.2.2.1,add_comm,Nat.coprime_self_add_right]; exact hab.symm
  by_cases hu : p ∣ t.1
  · have hv : ¬ p ∣ t.2.1 := fun hv =>
      Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hu,hv⟩ hab
    have hw : ¬ p ∣ t.2.2 := fun hw =>
      Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hu,hw⟩ hac
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpb hv,hpc hw⟩ hf.bc
  by_cases hv : p ∣ t.2.1
  · have hw : ¬ p ∣ t.2.2 := fun hw =>
      Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hv,hw⟩ hbc
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpa hu,hpc hw⟩ hf.ac
  exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpa hu,hpb hv⟩ hf.ab

end SquarefulTriples
