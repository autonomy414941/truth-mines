import TruthMines.PolynomialPowerFree.Periodic
import Mathlib.Data.Nat.ChineseRemainder

/-!
# Multiplicativity of the local density

The Chinese remainder bijection on roots works for all positive
coprime moduli, including those where the degree drops.
-/

open Polynomial Finset

noncomputable section

namespace PolynomialPowerFree

lemma same_residue (F : ℤ[X]) {q a b : ℕ} (he : a ≡ b [MOD q]) :
    q ∣ value F a ↔ q ∣ value F b := by
  rw [certifies, certifies, (ZMod.natCast_eq_natCast_iff ..).mpr he]

theorem rho_mul (F : ℤ[X]) {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (hc : u.Coprime v) :
    rho F (u*v) = rho F u * rho F v := by
  simp only [rho_eq_card, ← Nat.cast_mul, ← card_product]
  apply congrArg Nat.cast
  apply card_bij (fun i _ => (i % u, i % v))
  · intro i hi
    have h := (mem_filter.mp hi).2
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt i hu),
      (same_residue F (Nat.mod_modEq i u)).mpr ((dvd_mul_right ..).trans h)⟩,
      mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt i hv),
        (same_residue F (Nat.mod_modEq i v)).mpr ((dvd_mul_left ..).trans h)⟩⟩
  · intro i hi j hj h
    exact ((Nat.modEq_and_modEq_iff_modEq_mul hc).mp (Prod.mk.inj h)).eq_of_lt_of_lt
      (mem_range.mp (mem_filter.mp hi).1) (mem_range.mp (mem_filter.mp hj).1)
  · rintro ⟨i,j⟩ hij
    obtain ⟨hi,hj⟩ := mem_product.mp hij
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    have hi0 := mem_range.mp hi
    have hj0 := mem_range.mp hj
    obtain ⟨h₁,h₂⟩ := (Nat.chineseRemainder hc i j).property
    refine ⟨(Nat.chineseRemainder hc i j).val, mem_filter.mpr
      ⟨mem_range.mpr (Nat.chineseRemainder_lt_mul hc i j hu.ne' hv.ne'),
        hc.mul_dvd_of_dvd_of_dvd ((same_residue F h₁).mpr hi')
          ((same_residue F h₂).mpr hj')⟩, ?_⟩
    exact Prod.ext (Eq.trans h₁ (Nat.mod_eq_of_lt hi0)) (Eq.trans h₂ (Nat.mod_eq_of_lt hj0))

lemma frequency_mul (F : ℤ[X]) (k : ℕ) {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hc : u.Coprime v) :
    frequency F k (u*v) = frequency F k u * frequency F k v := by
  rw [frequency, mul_pow, rho_mul F (pow_pos hu _) (pow_pos hv _) (hc.pow k k),
    Nat.cast_mul, mul_pow, frequency, frequency, div_mul_div_comm]

lemma frequency_one (F : ℤ[X]) (k : ℕ) : frequency F k 1 = 1 := by
  simp [frequency, rho_eq_card]

/-- The squarefree product of a finite set of primes. -/
def modulus (s : Finset Nat.Primes) : ℕ := ∏ p ∈ s, p.val

lemma modulus_pos (s : Finset Nat.Primes) : 0 < modulus s :=
  prod_pos (fun p _ => p.property.pos)

lemma modulus_injective : Function.Injective modulus := by
  have inj : Function.Injective (fun p : Nat.Primes => p.val) := fun _ _ h => Subtype.ext h
  have he (s : Finset Nat.Primes) :
      (modulus s).primeFactors = s.image (fun p => p.val) := by
    rw [← Nat.primeFactors_prod (s := s.image (fun p => p.val)) (by
      intro p hp
      obtain ⟨q,_,rfl⟩ := mem_image.mp hp
      exact q.property), prod_image inj.injOn]; rfl
  intro s t h
  have hi := (he s).symm.trans ((congrArg Nat.primeFactors h).trans (he t))
  exact Finset.image_injective inj hi

lemma modulus_coprime {p : Nat.Primes} {s : Finset Nat.Primes} (hp : p ∉ s) :
    p.val.Coprime (modulus s) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro q hq
  exact (Nat.coprime_primes p.property q.property).mpr (fun he => hp (Subtype.ext he ▸ hq))

lemma modulus_insert {p : Nat.Primes} {s : Finset Nat.Primes} (hp : p ∉ s) :
    modulus (insert p s) = p.val * modulus s := prod_insert hp

lemma frequency_prod (F : ℤ[X]) (k : ℕ) (s : Finset Nat.Primes) :
    frequency F k (modulus s) = ∏ p ∈ s, frequency F k p.val := by
  induction s using Finset.induction_on with
  | empty => simp [modulus, frequency_one]
  | @insert p s hp ih =>
    rw [modulus_insert hp, frequency_mul _ _ p.property.pos (modulus_pos _) (modulus_coprime hp),
      ih, prod_insert hp]

end PolynomialPowerFree
