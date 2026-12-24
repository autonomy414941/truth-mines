module

public import TruthMines.Core.NumberTheory.Analytic.LargeSieve.InducedGauss
public import TruthMines.Core.NumberTheory.Sieve.SelbergLinearForms

/-! # Gallagher's pre-sifted large sieve

Logarithmic conductor weights in the sieve for coefficients supported on integers free
of small prime factors. The proof uses the ordinary additive Farey inequality, the
orthogonality of genuine character lifts with distinct primitive conductors, and the
dimension-one Selberg harmonic denominator.

Reference: P. X. Gallagher, *A large sieve density estimate near σ = 1*,
Invent. Math. 11 (1970), 329–339, Lemma 4; the sharp interval constant is in
Friedlander–Iwaniec, *Opera de Cribro*, AMS Colloquium Publications 57 (2010),
Theorem 9.11; J. Thorner and A. Zaman,
*An explicit version of Bombieri's log-free density estimate and Sárközy's theorem
for shifted primes*, arXiv:2208.11123v4, Lemma 5.1.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic.LargeSieve

open Finset Complex DirichletCharacter TruthMines.Core.NumberTheory.Sieve
open scoped Classical

/-- The Selberg harmonic lower bound in its squarefree cofactor form. -/
theorem log_add_one_le_squarefree_totient_sum {q : ℕ} (hq : 1 ≤ q) (z : ℕ) :
    Real.log ((z : ℝ)+1) ≤ ((q : ℝ)/q.totient) *
      ∑ d ∈ (Icc 1 z).filter (fun d => Squarefree d ∧ d.Coprime q),
        (d.totient : ℝ)⁻¹ := by
  classical
  let P := ∏ p ∈ (Icc 1 z).filter (fun p : ℕ => p.Prime ∧ ¬p ∣ q), p
  have hP : Squarefree P := Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp r hr hne => Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (mem_filter.mp hp).2.1 (mem_filter.mp hr).2.1).mpr hne))
    (fun p hp => (mem_filter.mp hp).2.1.squarefree)
  have hcop : P.Coprime q := Nat.Coprime.prod_left (fun p hp =>
    (mem_filter.mp hp).2.1.coprime_iff_not_dvd.mpr (mem_filter.mp hp).2.2)
  have hsol (d : ℕ) (hd : d ≠ 0) (hdP : d ∣ P) :
      linearFormSolutionCount 1 (fun _ => (q : ℤ)) (fun _ => 0) d = 1 :=
    linearFormSolutionCount_one_eq_one_of_coprime (Nat.pos_of_ne_zero hd) (hcop.coprime_dvd_left hdP) 0
  have hpos (p : ℕ) (hp : p.Prime) (hpP : p ∣ P) :
      0 < linearFormSolutionCount 1 (fun _ => (q : ℤ)) (fun _ => 0) p := by
    rw [hsol p hp.ne_zero hpP]; exact zero_lt_one
  have hlt (p : ℕ) (hp : p.Prime) (hpP : p ∣ P) :
      linearFormSolutionCount 1 (fun _ => (q : ℤ)) (fun _ => 0) p < p := by
    rw [hsol p hp.ne_zero hpP]; exact hp.one_lt
  let s := linearFormsBoundingSieve 1 (fun _ => (q : ℤ)) (fun _ => 0) 0 P hP hpos hlt
  have hh := log_add_one_le_div_totient_mul_selbergSum hq 0 0 hP hcop hpos hlt
    (fun p hp hpz hpq => dvd_prod_of_mem id (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_le,hpz⟩,hp,hpq⟩))
  change Real.log ((z:ℝ)+1) ≤ ((q:ℝ)/q.totient)*selbergSum s z at hh
  have hnu (d : ℕ) (hd : d ∣ P) : s.nu d = (d:ℝ)⁻¹ := by
    have hd0 := ne_zero_of_dvd_ne_zero hP.ne_zero hd
    rw [linearFormsBoundingSieve_nu_apply _ _ _ _ _ _ _ _ hd0, hsol _ hd0 hd]
    simp [one_div]
  have hterm (d : ℕ) (hd : d ∣ P) : s.selbergTerms d = (d.totient:ℝ)⁻¹ := by
    have hd0 := ne_zero_of_dvd_ne_zero hP.ne_zero hd
    rw [BoundingSieve.selbergTerms_apply, hnu d hd]
    have ht : (d.totient : ℝ) = d * ∏ p ∈ d.primeFactors, (1 - (p:ℝ)⁻¹) := by
      simpa [one_div] using congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors d)
    have hprod : (∏ p ∈ d.primeFactors, (1 - s.nu p)⁻¹) =
        (∏ p ∈ d.primeFactors, (1 - (p:ℝ)⁻¹))⁻¹ := by
      rw [Finset.prod_inv_distrib]
      congr 1
      apply Finset.prod_congr rfl
      intro p hp
      rw [hnu p ((Nat.dvd_of_mem_primeFactors hp).trans hd)]
    rw [hprod, ht]
    have hdR : (d:ℝ) ≠ 0 := by exact_mod_cast hd0
    have hprod0 : 0 < ∏ p ∈ d.primeFactors, (1 - (p:ℝ)⁻¹) := by
      apply Finset.prod_pos
      intro p hp
      have hp1 : (1:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
      exact sub_pos.mpr (inv_lt_one₀ (by linarith) |>.mpr hp1)
    field_simp [hdR,hprod0.ne']
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [selbergSum]
  have hsp : s.prodPrimes = P := linearFormsBoundingSieve_prodPrimes _ _ _ _ _ _ _ _
  rw [hsp]
  rw [sum_congr rfl (fun d hd => hterm d (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1))]
  apply sum_le_sum_of_subset_of_nonneg
  · intro d hd
    obtain ⟨hdP,hdz⟩ := mem_filter.mp hd
    have hdd := Nat.dvd_of_mem_divisors hdP
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hdP,hdz⟩,
      hP.squarefree_of_dvd hdd,hcop.coprime_dvd_left hdd⟩
  · intros; positivity

private theorem lifted_character_energy {q r : ℕ} [NeZero q] [NeZero (q*r)]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hr : Squarefree r) (hcop : q.Coprime r) (S : Finset ℤ) (a : ℤ → ℂ)
    (hS : ∀ n ∈ S, a n ≠ 0 → IsCoprime n ((q*r : ℕ) : ℤ)) :
    (q : ℝ) * ‖∑ n ∈ S, a n * χ (n : ZMod q)‖ ^ 2 =
      ‖∑ u : (ZMod (q*r))ˣ, (χ.changeLevel (dvd_mul_right q r))⁻¹ u *
          (∑ n ∈ S, a n * ZMod.stdAddChar ((n : ZMod (q*r)) * (u : ZMod (q*r))))‖ ^ 2 := by
  let ψ := χ.changeLevel (dvd_mul_right q r)
  let e := ZMod.stdAddChar (N := q*r)
  let G := gaussSum ψ⁻¹ e
  have hprimInv : χ⁻¹.IsPrimitive := by
    rw [isPrimitive_def, conductor_inv]; exact hχ
  have hG : ‖G‖ ^ 2 = q := by
    dsimp [G,ψ,e]
    rw [← map_inv]
    exact norm_gaussSum_sq_changeLevel hprimInv hr hcop
  rw [← hG, ← mul_pow, ← norm_mul]
  congr 2
  calc G * (∑ n ∈ S, a n * χ (n : ZMod q)) =
      ∑ n ∈ S, a n * gaussSum ψ⁻¹ (e.mulShift (n : ZMod (q*r))) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n hn
        by_cases ha : a n = 0
        · simp [ha]
        · let u := ZMod.unitOfIsCoprime n (hS n hn ha)
          have hu : (u : ZMod (q*r)) = (n : ZMod (q*r)) := ZMod.coe_unitOfIsCoprime _ _
          have hs := gaussSum_mulShift_eq ψ⁻¹ e u
          rw [inv_inv,hu] at hs
          have hχn : ψ (n : ZMod (q*r)) = χ (n : ZMod q) :=
            changeLevel_eq_cast_of_dvd' χ (dvd_mul_right q r) (hS n hn ha)
          rw [hs,hχn]
          dsimp [G]
          ring
    _ = ∑ u : ZMod (q*r), ψ⁻¹ u * (∑ n ∈ S, a n * e ((n : ZMod (q*r))*u)) := by
      simp only [gaussSum, Finset.mul_sum, AddChar.mulShift_apply]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intros; ring
    _ = _ := sum_zmod_eq_sum_units_of_nonunit_zero (fun u hu => by rw [(ψ⁻¹).map_nonunit hu,zero_mul])


private noncomputable def cofactorSet (Q q : ℕ) : Finset ℕ :=
  (Icc 1 (Q/q)).filter (fun r => Squarefree r ∧ r.Coprime q)

private noncomputable def primitiveSet (q : ℕ) : Finset (DirichletCharacter ℂ q) :=
  univ.filter (fun χ => χ.IsPrimitive)

private theorem mem_cofactorSet {Q q r : ℕ} :
    r ∈ cofactorSet Q q ↔ (1 ≤ r ∧ r ≤ Q/q) ∧ Squarefree r ∧ r.Coprime q := by
  simp [cofactorSet, mem_filter, mem_Icc]

private theorem mem_primitiveSet {q : ℕ} {χ : DirichletCharacter ℂ q} :
    χ ∈ primitiveSet q ↔ χ.IsPrimitive := by simp [primitiveSet]

private theorem cofactor_weight_le {Q q : ℕ} (hq : 1 ≤ q) (hqQ : q ≤ Q) :
    Real.log ((Q:ℝ)/q) ≤ (q:ℝ)/q.totient *
      ∑ r ∈ cofactorSet Q q, (r.totient:ℝ)⁻¹ := by
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hQR : (0:ℝ) < Q := by exact_mod_cast hq.trans hqQ
  have hlt : (Q:ℝ) / q ≤ (Q/q : ℕ) + 1 := by
    apply (div_le_iff₀ hqR).mpr
    exact_mod_cast (Nat.lt_mul_div_succ Q (show 0 < q by omega)).le.trans_eq (mul_comm _ _)
  refine (Real.log_le_log (div_pos hQR hqR) hlt).trans ?_
  exact log_add_one_le_squarefree_totient_sum hq (Q/q)

private noncomputable def liftIndex (i : Σ q : ℕ, Σ _ : ℕ, DirichletCharacter ℂ q) :
    Σ m : ℕ, DirichletCharacter ℂ m :=
  ⟨i.1 * i.2.1, i.2.2.changeLevel (dvd_mul_right _ _)⟩

private theorem liftIndex_injective_on (Q : ℕ) :
    Set.InjOn liftIndex
      ↑((Icc 1 Q).sigma (fun q => (cofactorSet Q q).sigma (fun _ => primitiveSet q))) := by
  classical
  rintro ⟨q,r,χ⟩ hx ⟨q',r',χ'⟩ hy h
  have hx' := mem_sigma.mp (show (⟨q,⟨r,χ⟩⟩ : Σ q : ℕ, Σ _ : ℕ, DirichletCharacter ℂ q) ∈ _ from hx)
  have hy' := mem_sigma.mp (show (⟨q',⟨r',χ'⟩⟩ : Σ q : ℕ, Σ _ : ℕ, DirichletCharacter ℂ q) ∈ _ from hy)
  dsimp only at hx' hy'
  have hq0 : q ≠ 0 := by have := (mem_Icc.mp hx'.1).1; omega
  have hq'0 : q' ≠ 0 := by have := (mem_Icc.mp hy'.1).1; omega
  have hr0 : r ≠ 0 := Nat.ne_of_gt (mem_cofactorSet.mp (mem_sigma.mp hx'.2).1).1.1
  have hr'0 : r' ≠ 0 := Nat.ne_of_gt (mem_cofactorSet.mp (mem_sigma.mp hy'.2).1).1.1
  let _ : NeZero (q*r) := ⟨mul_ne_zero hq0 hr0⟩
  let _ : NeZero (q'*r') := ⟨mul_ne_zero hq'0 hr'0⟩
  have hqχ : (χ.changeLevel (dvd_mul_right q r)).conductor = q := by
    rw [conductor_changeLevel]
    exact mem_primitiveSet.mp (mem_sigma.mp hx'.2).2
  have hqχ' : (χ'.changeLevel (dvd_mul_right q' r')).conductor = q' := by
    rw [conductor_changeLevel]
    exact mem_primitiveSet.mp (mem_sigma.mp hy'.2).2
  have hcon := congrArg (fun y : Σ m : ℕ, DirichletCharacter ℂ m => y.2.conductor) h
  dsimp [liftIndex] at hcon
  have hqq : q = q' := hqχ.symm.trans (hcon.trans hqχ')
  subst q'
  have hlev := congrArg Sigma.fst h
  change q*r = q*r' at hlev
  have hrr : r = r' := mul_left_cancel₀ hq0 hlev
  subst r'
  have hchar : χ.changeLevel (dvd_mul_right q r) = χ'.changeLevel (dvd_mul_right q r) := by
    have hh := (Sigma.mk.inj_iff.mp h).2
    exact eq_of_heq hh
  have he := changeLevel_injective (dvd_mul_right q r) hchar
  subst χ'
  rfl

private theorem weighted_primitive_le_farey (Q : ℕ) (S : Finset ℤ) (a : ℤ → ℂ)
    (hS : ∀ n ∈ S, a n ≠ 0 → ∀ m : ℕ, 1 ≤ m → m ≤ Q → IsCoprime n (m:ℤ)) :
    (∑ q ∈ Icc 1 Q, Real.log ((Q:ℝ)/q) *
      ∑ χ ∈ primitiveSet q, ‖∑ n ∈ S, a n * χ (n : ZMod q)‖ ^ 2) ≤
      ∑ m ∈ Icc 1 Q, ∑ b ∈ range m with b.Coprime m,
        ‖∑ n ∈ S, a n * fourier n ((b / m : ℝ) : UnitAddCircle)‖ ^ 2 := by
  classical
  let A : (Σ q : ℕ, Σ _ : ℕ, DirichletCharacter ℂ q) → ℝ :=
    fun i => ((i.1 : ℝ)/(i.1*i.2.1).totient) *
      ‖∑ n ∈ S, a n * i.2.2 (n : ZMod i.1)‖ ^ 2
  let B : (Σ m : ℕ, DirichletCharacter ℂ m) → ℝ := fun i =>
    if h : i.1 = 0 then 0 else
      let _ : NeZero i.1 := ⟨h⟩
      (i.1.totient : ℝ)⁻¹ *
        ‖∑ u : (ZMod i.1)ˣ, i.2⁻¹ u *
          (∑ n ∈ S, a n * ZMod.stdAddChar ((n : ZMod i.1)*(u : ZMod i.1)))‖ ^ 2
  let D := (Icc 1 Q).sigma (fun q => (cofactorSet Q q).sigma (fun _ => primitiveSet q))
  let E := (Icc 1 Q).sigma (fun m => (univ : Finset (DirichletCharacter ℂ m)))
  have hmap : ∀ i ∈ D, liftIndex i ∈ E := by
    rintro ⟨q,r,χ⟩ hi
    obtain ⟨hq,hrest⟩ := mem_sigma.mp hi
    dsimp only at hq hrest
    have hr := mem_cofactorSet.mp (mem_sigma.mp hrest).1
    dsimp only at hr
    have hq1 := (mem_Icc.mp hq).1
    have hqr : q*r ≤ Q := by
      rw [mul_comm q r]
      exact (Nat.le_div_iff_mul_le (by omega : 0 < q)).mp hr.1.2
    change (⟨q*r,χ.changeLevel (dvd_mul_right q r)⟩ : Σ m : ℕ, DirichletCharacter ℂ m) ∈ E
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hq1 hr.1.1,hqr⟩,mem_univ _⟩
  have hAB : ∀ i ∈ D, A i = B (liftIndex i) := by
    rintro ⟨q,r,χ⟩ hi
    obtain ⟨hq, hrest⟩ := mem_sigma.mp hi
    dsimp only at hq hrest
    have hr := mem_cofactorSet.mp (mem_sigma.mp hrest).1
    have hχ := mem_primitiveSet.mp (mem_sigma.mp hrest).2
    have hqr : 1 ≤ q*r ∧ q*r ≤ Q := mem_Icc.mp (mem_sigma.mp (hmap _ hi)).1
    dsimp only at hr hχ
    let _ : NeZero q := ⟨by have := (mem_Icc.mp hq).1; omega⟩
    let _ : NeZero (q*r) := ⟨by omega⟩
    have h := lifted_character_energy χ hχ hr.2.1 hr.2.2.symm S a
      (fun n hn ha => hS n hn ha (q*r) hqr.1 hqr.2)
    simp only [A,B,liftIndex, dite_eq_right (NeZero.ne (q*r))]
    rw [← h]
    ring
  have hsum : (∑ i ∈ D, A i) ≤ ∑ i ∈ E, B i := by
    rw [sum_congr rfl hAB, ← Finset.sum_image (liftIndex_injective_on Q)]
    exact sum_le_sum_of_subset_of_nonneg
      (fun y hy => by obtain ⟨x,hx,rfl⟩ := mem_image.mp hy; exact hmap x hx)
      (fun _ _ _ => by dsimp [B]; split <;> positivity)
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, ((q:ℝ)/q.totient *
        ∑ r ∈ cofactorSet Q q, (r.totient:ℝ)⁻¹) *
        ∑ χ ∈ primitiveSet q, ‖∑ n ∈ S, a n * χ (n : ZMod q)‖ ^ 2 := by
      apply sum_le_sum
      intro q hq
      exact mul_le_mul_of_nonneg_right
        (cofactor_weight_le (mem_Icc.mp hq).1 (mem_Icc.mp hq).2) (by positivity)
    _ = ∑ i ∈ D, A i := by
      simp only [D, sum_sigma, A]
      apply sum_congr rfl
      intro q _
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      apply sum_congr rfl
      intro r hr
      rw [← mul_assoc, Finset.mul_sum]
      apply sum_congr rfl
      intro χ _
      have hcop := (mem_cofactorSet.mp hr).2.2.symm
      rw [Nat.totient_mul hcop,Nat.cast_mul]
      ring
    _ ≤ ∑ i ∈ E, B i := hsum
    _ = _ := by
      simp only [E, sum_sigma]
      apply sum_congr rfl
      intro m hm
      let _ : NeZero m := ⟨by have := (mem_Icc.mp hm).1; omega⟩
      let F : ZMod m → ℂ := fun u => ∑ n ∈ S, a n * ZMod.stdAddChar ((n : ZMod m)*u)
      simp only [B,dite_eq_right (NeZero.ne m)]
      rw [← sum_units_eq_sum_coprime S a]
      have hpos : (0:ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos m)
      change (∑ ψ : DirichletCharacter ℂ m, (m.totient:ℝ)⁻¹ *
        ‖∑ u : (ZMod m)ˣ, ψ⁻¹ u * F u‖ ^ 2) = ∑ u : (ZMod m)ˣ, ‖F u‖ ^ 2
      rw [← mul_sum]
      have hi := Fintype.sum_equiv (Equiv.inv (DirichletCharacter ℂ m))
        (fun ψ => ‖∑ u : (ZMod m)ˣ, ψ⁻¹ u * F u‖ ^ 2)
        (fun ψ => ‖∑ u : (ZMod m)ˣ, ψ u * F u‖ ^ 2) (fun _ => rfl)
      rw [hi,dirichlet_character_parseval_units, ← mul_assoc, inv_mul_cancel₀ hpos.ne',one_mul]

/-- **Gallagher's pre-sifted large sieve**. Only coefficients supported on integers coprime
to every positive modulus up to Q enter the sum. The exact logarithmic conductor weight
and the ordinary additive large sieve's interval constant are retained. -/
theorem presifted_multiplicative_large_sieve (Q : ℕ) (M : ℤ) (N : ℕ) (a : ℤ → ℂ)
    (hS : ∀ n ∈ Ioc M (M+N), a n ≠ 0 → ∀ m : ℕ, 1 ≤ m → m ≤ Q → IsCoprime n (m:ℤ)) :
    ∑ q ∈ Icc 1 Q, Real.log ((Q:ℝ)/q) *
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ‖∑ n ∈ Ioc M (M+N), a n * χ (n : ZMod q)‖ ^ 2 ≤
      (N - 1 + (Q:ℝ)^2) * ∑ n ∈ Ioc M (M+N), ‖a n‖ ^ 2 := by
  classical
  exact (weighted_primitive_le_farey Q _ a hS).trans (farey_large_sieve Q M N a)


/-- A nonzero coefficient supported away from prime factors at most Q is coprime
to every positive modulus at most Q. -/
theorem isCoprime_of_no_small_prime_dvd {Q : ℕ} {n : ℤ}
    (h : ∀ p : ℕ, p.Prime → p ≤ Q → ¬(p:ℤ) ∣ n)
    {m : ℕ} (hm : 1 ≤ m) (hmQ : m ≤ Q) : IsCoprime n (m:ℤ) := by
  rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
  apply Nat.Coprime.symm
  apply Nat.coprime_of_dvd
  intro p hp hpm hpn
  exact h p hp ((Nat.le_of_dvd hm hpm).trans hmQ) (Int.natCast_dvd.mpr hpn)

/-- Gallagher's pre-sifted inequality in the usual formulation with no prime factor
at most Q in the support of the coefficients (equivalently, P⁻(n)>Q). -/
theorem presifted_multiplicative_large_sieve_prime_free (Q : ℕ) (M : ℤ) (N : ℕ) (a : ℤ → ℂ)
    (hS : ∀ n ∈ Ioc M (M+N), a n ≠ 0 → ∀ p : ℕ, p.Prime → p ≤ Q → ¬(p:ℤ) ∣ n) :
    ∑ q ∈ Icc 1 Q, Real.log ((Q:ℝ)/q) *
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ‖∑ n ∈ Ioc M (M+N), a n * χ (n : ZMod q)‖ ^ 2 ≤
      (N - 1 + (Q:ℝ)^2) * ∑ n ∈ Ioc M (M+N), ‖a n‖ ^ 2 := by
  exact presifted_multiplicative_large_sieve Q M N a
    (fun n hn ha m hm hmQ => isCoprime_of_no_small_prime_dvd (hS n hn ha) hm hmQ)


/-- The source formulation for integer cutoffs, with the sum over integers with no prime factor
at most Q, for arbitrary (not necessarily pre-sifted) coefficients. -/
theorem presifted_multiplicative_large_sieve_filtered (Q : ℕ) (M : ℤ) (N : ℕ) (a : ℤ → ℂ) :
    ∑ q ∈ Icc 1 Q, Real.log ((Q:ℝ)/q) *
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ‖∑ n ∈ (Ioc M (M+N)).filter
              (fun n => ∀ p : ℕ, p.Prime → p ≤ Q → ¬(p:ℤ) ∣ n),
            a n * χ (n : ZMod q)‖ ^ 2 ≤
      (N - 1 + (Q:ℝ)^2) * ∑ n ∈ (Ioc M (M+N)).filter
        (fun n => ∀ p : ℕ, p.Prime → p ≤ Q → ¬(p:ℤ) ∣ n), ‖a n‖ ^ 2 := by
  classical
  let R : ℤ → Prop := fun n => ∀ p : ℕ, p.Prime → p ≤ Q → ¬(p:ℤ) ∣ n
  let b : ℤ → ℂ := fun n => if R n then a n else 0
  have hb (n : ℤ) (hn : b n ≠ 0) : R n := by
    by_contra hz
    exact hn (by simp [b,hz])
  have h := presifted_multiplicative_large_sieve_prime_free Q M N b (fun n _ hn => hb n hn)
  have hp (q : ℕ) (χ : DirichletCharacter ℂ q) :
      ∑ n ∈ Ioc M (M+N), b n * χ (n : ZMod q) =
        ∑ n ∈ (Ioc M (M+N)).filter R, a n * χ (n : ZMod q) := by
    rw [sum_filter]
    apply sum_congr rfl
    intro n _
    dsimp [b]
    split_ifs <;> simp
  have he : ∑ n ∈ Ioc M (M+N), ‖b n‖ ^ 2 =
      ∑ n ∈ (Ioc M (M+N)).filter R, ‖a n‖ ^ 2 := by
    rw [sum_filter]
    apply sum_congr rfl
    intro n _
    dsimp [b]
    split_ifs <;> simp
  simpa only [hp,he,R] using h

end TruthMines.Core.NumberTheory.Analytic.LargeSieve
