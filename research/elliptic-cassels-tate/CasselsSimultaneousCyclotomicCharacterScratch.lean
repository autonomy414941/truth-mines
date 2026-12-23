import CasselsUnramifiedSimultaneousModulusScratch
import CasselsSimultaneousCharacterAvoidanceScratch
import Mathlib.Data.Nat.Factorization.Basic

set_option autoImplicit false
noncomputable section

namespace CasselsSimultaneousCyclotomicCharacterScratch

open TruthMines.Core.NumberTheory.Transcendence
open CasselsUnramifiedSimultaneousModulusScratch CasselsSimultaneousCharacterAvoidanceScratch
open scoped BigOperators Classical

private theorem orderOf_cut_power {G : Type} [Group G] [Finite G] (x : G) (s : ℕ)
    (hs : s ∣ orderOf x) :
    orderOf (x^(orderOf x / s)) = s := by
  let d := orderOf x
  let t := d/s
  have hdt : t*s = d := Nat.div_mul_cancel hs
  have hn : d ≠ 0 := (orderOf_pos x).ne'
  have ht : 0 < t := Nat.pos_of_ne_zero (fun e => hn (by rw [e,zero_mul] at hdt; exact hdt.symm))
  have hs₀ : 0 < s := Nat.pos_of_ne_zero (fun e => hn (by rw [e,mul_zero] at hdt; exact hdt.symm))
  apply (orderOf_eq_iff hs₀).2
  refine ⟨?_,fun n hn hn₀ he => ?_⟩
  · change (x^t)^s = 1
    rw [← pow_mul,hdt,pow_orderOf_eq_one]
  · have hv : d ∣ t*n := orderOf_dvd_of_pow_eq_one (by rwa [pow_mul])
    rw [← hdt] at hv
    exact (not_le.mpr hn) (Nat.le_of_dvd hn₀ (Nat.dvd_of_mul_dvd_mul_left ht hv))

private theorem primePower_order_of_good_test {G M : Type} [Group G] [Finite G] [Monoid M]
    (φ : G →* M) (x : G) {p a b : ℕ} (hp : p.Prime)
    (hDiv : p^(a+b) ∣ orderOf x) (hgood : φ (x^(orderOf x / p^b)) ≠ 1) :
    p^a ∣ orderOf (φ x) := by
  let N := orderOf x
  let d := orderOf (φ x)
  have hdN : d ∣ N := orderOf_map_dvd φ x
  obtain ⟨r,hr⟩ := hdN
  have hN₀ : N ≠ 0 := (orderOf_pos x).ne'
  have hd₀ : d ≠ 0 := fun e => hN₀ (by rw [hr,e,zero_mul])
  have hr₀ : r ≠ 0 := fun e => hN₀ (by rw [hr,e,mul_zero])
  by_contra he
  have hf₀ : d.factorization p < a :=
    Nat.lt_of_not_ge (fun h => he ((hp.pow_dvd_iff_le_factorization hd₀).2 h))
  have hf := (hp.pow_dvd_iff_le_factorization hN₀).1 hDiv
  rw [hr,Nat.factorization_mul hd₀ hr₀,Finsupp.add_apply] at hf
  have hpr : p^b ∣ r := (hp.pow_dvd_iff_le_factorization hr₀).2 (by omega)
  have hpb : d ∣ N / p^b := by
    obtain ⟨m,hm⟩ := hpr
    have ha : N = (d*m)*p^b := by rw [hr,hm]; ac_rfl
    rw [ha,Nat.mul_div_cancel _ (pow_pos hp.pos _)]
    exact dvd_mul_right _ _
  apply hgood
  rw [map_pow]
  exact orderOf_dvd_iff_pow_eq_one.mp hpb

private theorem prime_avoids_prod {I : Type} [DecidableEq I] (r : I → ℕ) (s : Finset I)
    {p : ℕ} (hp : p.Prime) (h : ∀ i ∈ s, ¬ p ∣ r i) :
    ¬ p ∣ ∏ i ∈ s, r i := by
  induction s using Finset.induction_on with
  | empty => simpa using hp.not_dvd_one
  | insert i s hi his =>
    rw [Finset.prod_insert hi,hp.dvd_mul,not_or]
    exact ⟨h i (Finset.mem_insert_self _ _),his (fun j hj => h j (Finset.mem_insert_of_mem hj))⟩

/-- One modulus, avoiding all small rational primes, suffices for
finitely many specified prime-power divisibilities in Frobenius
orders. Simultaneously the character is nontrivial at minus one;
no second archimedean correction is required. -/
theorem exists_simultaneous_odd_character (I : Type) [Fintype I]
    (q ℓ a : I → ℕ) (B : ℕ) (hB : 2 ≤ B)
    (hq : ∀ i, 1 < q i) (hqB : ∀ i, q i ≤ B) (hℓ : ∀ i, (ℓ i).Prime) :
    ∃ m : ℕ, 2 < m ∧ (∀ p : ℕ, p.Prime → p ≤ B → ¬ p ∣ m) ∧
      ∃ φ : (ZMod m)ˣ →* qbar, φ (-1) ≠ 1 ∧
        ∀ i, ∃ u : (ZMod m)ˣ, (u : ZMod m) = q i ∧ ℓ i ^ a i ∣ orderOf (φ u) := by
  let n := B + 2*Fintype.card I + 2
  have hnB : B < n := by dsimp [n]; omega
  have hnc : 2*Fintype.card I < n := by dsimp [n]; omega
  have hn2 : 2 ≤ n := by dsimp [n]; omega
  have hBig (i : I) : n < (ℓ i)^n :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (hℓ i).two_le _)
  have hPrime (i : I) : ∃ r, r.Prime ∧ B < r ∧
      ∃ u : (ZMod r)ˣ, (u : ZMod r) = q i ∧ orderOf u = ℓ i ^ (a i+n) := by
    have hC : 2 ≤ a i+n := by omega
    have hc : a i+n-2+2 = a i+n := Nat.sub_add_cancel hC
    have hb : B < ℓ i ^ (a i+n-2+2) := by
      rw [hc]
      exact (hnB.trans (hBig i)).trans_le (Nat.pow_le_pow_right (hℓ i).pos (by omega))
    obtain ⟨r,hr,hbr,u,hv,ho⟩ := exists_prime_modulus_with_prime_power_order
      (q i) (ℓ i) (a i+n-2) B (hq i) (hℓ i) hb
    exact ⟨r,hr,hbr,u,hv,ho.trans (congrArg (fun s : ℕ => ℓ i ^ s) hc)⟩
  choose r hr hBr u₀ hu₀ ho₀ using hPrime
  obtain ⟨r₀,hrB,hr₀⟩ := Nat.exists_infinite_primes (B+1)
  let m := r₀ * ∏ i, r i
  have hrB' : B < r₀ := by omega
  have hmp : 0 < m := Nat.mul_pos hr₀.pos (Finset.prod_pos (fun i _ => (hr i).pos))
  letI : NeZero m := ⟨hmp.ne'⟩
  have h₂ : 2 < m := (hB.trans_lt hrB').trans_le (Nat.le_of_dvd hmp (dvd_mul_right _ _))
  have hAvoid (p : ℕ) (hp : p.Prime) (hpB : p ≤ B) : ¬ p ∣ m := by
    have h₀ : ¬ p ∣ r₀ := fun h => ((Nat.dvd_prime hr₀).1 h).elim hp.ne_one
      (fun h => (not_le.mpr hrB') (h ▸ hpB))
    have hi (i : I) : ¬ p ∣ r i := fun h => ((Nat.dvd_prime (hr i)).1 h).elim hp.ne_one
      (fun h => (not_le.mpr (hBr i)) (h ▸ hpB))
    exact fun hd => (hp.dvd_mul.1 hd).elim h₀ (prime_avoids_prod r Finset.univ hp (fun i _ => hi i))
  have hCoprime (i : I) : (q i).Coprime m := by
    change Nat.gcd (q i) m = 1
    by_contra he
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd he
    have hqv : p ∣ q i := dvd_trans hd (Nat.gcd_dvd_left _ _)
    exact hAvoid p hp ((Nat.le_of_dvd (by have := hq i; omega) hqv).trans (hqB i))
      (dvd_trans hd (Nat.gcd_dvd_right _ _))
  let u (i : I) : (ZMod m)ˣ := ZMod.unitOfCoprime (q i) (hCoprime i)
  have hOrder (i : I) : ℓ i ^ (a i+n) ∣ orderOf (u i) := by
    let dv : r i ∣ m := dvd_trans (Finset.dvd_prod_of_mem r (Finset.mem_univ i)) (dvd_mul_left _ _)
    let e := Units.map (ZMod.castHom dv (ZMod (r i))).toMonoidHom
    have he : e (u i) = u₀ i := by
      apply Units.ext
      change ZMod.castHom dv (ZMod (r i)) (q i : ZMod m) = _
      rw [map_natCast,hu₀ i]
    rw [← ho₀ i,← he]
    exact orderOf_map_dvd e (u i)
  let s (i : I) := (ℓ i)^n
  have hs (i : I) : s i ∣ orderOf (u i) :=
    (pow_dvd_pow (ℓ i) (Nat.le_add_left n (a i))).trans (hOrder i)
  let g : Option I → (ZMod m)ˣ :=
    Option.elim' (-1) (fun i => (u i)^(orderOf (u i) / s i))
  have hSign : orderOf (-1 : (ZMod m)ˣ) = 2 := by
    apply (orderOf_eq_iff (by decide : 0 < 2)).2
    refine ⟨by simp [pow_two],fun k hk hk₀ he => ?_⟩
    have hk₁ : k = 1 := by omega
    rw [hk₁,pow_one] at he
    have he' : -(1 : ZMod m) = 1 := congrArg Units.val he
    have hz : (2 : ZMod m) = 0 := by linear_combination -he'
    have hdiv : m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 m).1 (by exact hz)
    exact (not_le.mpr h₂) (Nat.le_of_dvd (by decide) hdiv)
  have hTest (i : I) : orderOf ((u i)^(orderOf (u i) / s i)) = s i :=
    orderOf_cut_power (u i) (s i) (hs i)
  have hg : ∑ i : Option I, (1 : ℚ) / orderOf (g i) < 1 := by
    rw [Fintype.sum_option]
    change (1:ℚ) / orderOf (-1 : (ZMod m)ˣ) +
      ∑ i : I, (1:ℚ) / orderOf ((u i)^(orderOf (u i) / s i)) < 1
    simp only [hSign,hTest,Nat.cast_ofNat]
    have hsum : (∑ i : I, (1:ℚ) / (s i : ℚ)) ≤ (Fintype.card I : ℚ) / n := by
      calc
        _ ≤ ∑ _ : I, (1:ℚ) / n := Finset.sum_le_sum fun i _ =>
          one_div_le_one_div_of_le (by exact_mod_cast (show 0 < n by omega))
            (by exact_mod_cast (hBig i).le)
        _ = _ := by simp [div_eq_mul_inv]
    have hnq : (0:ℚ) < n := by exact_mod_cast (show 0 < n by omega)
    have hh : (Fintype.card I : ℚ) / n < 1/2 := by
      apply (div_lt_iff₀ hnq).2
      have hc : (2*Fintype.card I : ℚ) < n := by exact_mod_cast hnc
      linarith
    linarith [hsum.trans_lt hh]
  obtain ⟨φ,hφ⟩ := exists_character_avoiding (Option I) g hg
  refine ⟨m,h₂,hAvoid,φ,hφ none,fun i => ⟨u i,rfl,?_⟩⟩
  exact primePower_order_of_good_test φ (u i) (hℓ i) (hOrder i) (hφ (some i))

#print axioms exists_simultaneous_odd_character

end CasselsSimultaneousCyclotomicCharacterScratch
