module

public import TruthMines.Results.PrimeProgressionUnion.Moment

/-!
# Finding many intersections away from a common point
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.PrimeProgressionUnion


/-- If the union is small there are m progressions through one point,
each containing at least 3K points of multiplicity strictly greater than m. -/
private theorem select_progressions (A : Finset ℕ) (X : Finset ℤ) (R : ℕ → ℤ → Prop)
    {K m : ℕ} (hsmall : #X * m < #A * K)
    (hsize : ∀ q ∈ A, 5*K ≤ #{x ∈ X | R q x}) :
    ∃ y ∈ X, ∃ B ⊆ A, #B = m ∧ ∀ q ∈ B, R q y ∧
      3*K ≤ #{x ∈ X | R q x ∧ m < #{p ∈ A | R p x}} := by
  let rich := fun x => m < #{p ∈ A | R p x}
  let good := fun q => 3*K ≤ #{x ∈ X | R q x ∧ rich x}
  let G := {q ∈ A | good q}
  let H := {q ∈ A | ¬ good q}
  have hg : #G + #H = #A := card_filter_add_card_filter_not good
  have bad : #H * (2*K) ≤ #X * m := by
    calc
      _ = ∑ _ ∈ H, 2*K := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ q ∈ H, #{x ∈ X | R q x ∧ ¬ rich x} := by
        apply sum_le_sum
        intro q hq
        obtain ⟨ha,hb⟩ := mem_filter.mp hq
        have h := card_filter_add_card_filter_not (s := X.filter (fun x => R q x)) rich
        rw [filter_filter, filter_filter] at h
        have := hsize q ha
        unfold good at hb
        omega
      _ = ∑ x ∈ X, #{q ∈ H | R q x ∧ ¬ rich x} := flip_count H X _
      _ ≤ _ := by
        rw [← smul_eq_mul]
        apply sum_le_card_nsmul
        intro x _
        by_cases hr : rich x
        · simp [hr]
        exact (card_le_card (show {q ∈ H | R q x ∧ ¬ rich x} ⊆ {q ∈ A | R q x} from
          fun q hq => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1,
            (mem_filter.mp hq).2.1⟩)).trans (le_of_not_gt hr)
  have he : ∃ y ∈ X, m ≤ #{q ∈ G | R q y} := by
    by_contra! h
    have low : #G * (3*K) ≤ #X * m := by
      calc
        _ = ∑ _ ∈ G, 3*K := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ q ∈ G, #{x ∈ X | R q x} := by
          refine sum_le_sum fun q hq => (show good q from (mem_filter.mp hq).2).trans ?_
          exact card_le_card fun x hx =>
            mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.1⟩
        _ = ∑ y ∈ X, #{q ∈ G | R q y} := flip_count G X R
        _ ≤ _ := by rw [← smul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun y hy => (h y hy).le
    rw [← hg, add_mul] at hsmall
    nlinarith
  obtain ⟨y,hy,hy'⟩ := he
  obtain ⟨B,hB,hc⟩ := exists_subset_card_eq hy'
  refine ⟨y,hy,B,?_,hc,?_⟩
  · exact fun q hq => (mem_filter.mp (mem_filter.mp (hB hq)).1).1
  · exact fun q hq => ⟨(mem_filter.mp (hB hq)).2, (mem_filter.mp (mem_filter.mp (hB hq)).1).2⟩

private def through (a : ℕ → ℤ) (p : ℕ) (x : ℤ) : Prop := (p : ℤ) ∣ x - a p

private theorem unique_point {N p q : ℕ} {a : ℕ → ℤ} {x z : ℤ}
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (hl : N ≤ p*q)
    (hx : x ∈ Icc (1 : ℤ) N) (hz : z ∈ Icc (1 : ℤ) N)
    (hpx : through a p x) (hpz : through a p z)
    (hqx : through a q x) (hqz : through a q z) : x = z := by
  have hdiv {r : ℕ} (ha : through a r x) (hb : through a r z) : r ∣ (x-z).natAbs := by
    apply Int.natCast_dvd.mp
    simpa only [sub_sub_sub_cancel_right] using dvd_sub ha hb
  have h := ((Nat.coprime_primes hp hq).mpr hne).mul_dvd_of_dvd_of_dvd
    (hdiv hpx hpz) (hdiv hqx hqz)
  rw [mem_Icc] at hx hz
  by_contra e
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr e)) h
  omega

private def meets (X : Finset ℤ) (a : ℕ → ℤ) (y : ℤ) (p q : ℕ) : Prop :=
  p ≠ q ∧ ∃ x ∈ X, x ≠ y ∧ through a q x ∧ through a p x

/-- Count the other primes at each of the rich points. For a fixed q the
primes counted at distinct points are disjoint. -/
private theorem many_meetings {A : Finset ℕ} {X : Finset ℤ} {a : ℕ → ℤ} {y : ℤ}
    {N q m K : ℕ} (_hK : 1 ≤ K) (hX : X ⊆ Icc (1 : ℤ) N) (hq : q.Prime)
    (hA : ∀ p ∈ A, p.Prime ∧ N ≤ p*q)
    (hr : 3*K ≤ #{x ∈ X | through a q x ∧ m < #{p ∈ A | through a p x}}) :
    2*K*m ≤ #{p ∈ A | meets X a y p q} := by
  let R := ({x ∈ X | through a q x ∧ m < #{p ∈ A | through a p x}}).erase y
  have hR : 2*K ≤ #R := by
    apply le_trans _ pred_card_le_card_erase
    omega
  let H := {p ∈ A | meets X a y p q}
  calc
    _ ≤ #R * m := Nat.mul_le_mul_right _ hR
    _ = ∑ _x ∈ R, m := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ x ∈ R, #{p ∈ H | through a p x} := by
      apply sum_le_sum
      intro x hx
      obtain ⟨hne,hx'⟩ := mem_erase.mp hx
      obtain ⟨hx'',hqx,hd⟩ := mem_filter.mp hx'
      refine le_trans (b := #(({p ∈ A | through a p x}).erase q))
        (le_trans (by omega) pred_card_le_card_erase) (card_le_card ?_)
      intro p hp
      obtain ⟨hn,hp'⟩ := mem_erase.mp hp
      obtain ⟨ha,hpx⟩ := mem_filter.mp hp'
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨ha, hn, x, hx'', hne, hqx, hpx⟩, hpx⟩
    _ = ∑ p ∈ H, #{x ∈ R | through a p x} := flip_count R H (fun x p => through a p x)
    _ ≤ ∑ _p ∈ H, 1 := by
      refine sum_le_sum fun p hp => card_le_one.mpr ?_
      obtain ⟨ha,hn,_⟩ := mem_filter.mp hp
      intro x hx z hz
      obtain ⟨hx',hpx⟩ := mem_filter.mp hx
      obtain ⟨hz',hpz⟩ := mem_filter.mp hz
      obtain ⟨hx'',hqx,_⟩ := mem_filter.mp (mem_of_mem_erase hx')
      obtain ⟨hz'',hqz,_⟩ := mem_filter.mp (mem_of_mem_erase hz')
      exact unique_point (hA p ha).1 hq hn (hA p ha).2 (hX hx'') (hX hz'') hpx hpz hqx hqz
    _ = _ := by simp [H]


private theorem progression_size {N p K : ℕ} (a : ℕ → ℤ)
    (hp : 0 < p) (h : 5*K*p ≤ N) {X : Finset ℤ}
    (hX : ∀ x ∈ Icc (1 : ℤ) N, (p : ℤ) ∣ x - a p → x ∈ X) :
    5*K ≤ #{x ∈ X | through a p x} := by
  let r := (a p - 1) % (p : ℤ)
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have hr : r < p := Int.emod_lt_of_pos _ hp'
  have hr' : 0 ≤ r := Int.emod_nonneg _ hp'.ne'
  let f (i : ℕ) := 1 + r + (i : ℤ) * p
  rw [← card_range (5*K)]
  apply card_le_card_of_injOn f
  · intro i hi
    have hu : (i+1)*p ≤ N := (Nat.mul_le_mul_right _ (mem_range.mp hi)).trans h
    have hu' : ((i : ℤ)+1)*p ≤ N := by exact_mod_cast hu
    have hfx : f i ∈ Icc (1 : ℤ) N := by
      rw [mem_Icc]
      unfold f
      have : (0 : ℤ) ≤ ↑i * p := by positivity
      rw [add_mul, one_mul] at hu'
      omega
    have hd : (p : ℤ) ∣ f i - a p := by
      refine ⟨i - (a p - 1) / p, ?_⟩
      unfold f r
      rw [Int.emod_def]
      ring
    exact mem_filter.mpr ⟨hX _ hfx hd, hd⟩
  · intro i _ l _ he
    exact_mod_cast (mul_right_cancel₀ hp'.ne' (add_left_cancel he) : (i : ℤ) = l)

private theorem offset {A B : Finset ℕ} {a : ℕ → ℤ} {X : Finset ℤ} {N K : ℕ}
    (hX : X ⊆ Icc (1 : ℤ) N)
    (hA : ∀ p ∈ A, p.Prime ∧ N ≤ 20*K*p)
    (hl : ∀ p ∈ A, ∀ q ∈ A, N ≤ p*q)
    (hB : B ⊆ A) {y : ℤ} (hy : y ∈ X) (hb : ∀ q ∈ B, through a q y)
    {p q : ℕ} (hp : p ∈ A) (hq : q ∈ B) (hmeet : meets X a y p q) :
    ¬ (p : ℤ) ∣ a p - y ∧
    ∃ j : ℤ, (p : ℤ) ∣ a p - y - j * q ∧ j.natAbs ≤ 20*K := by
  obtain ⟨hne,x,hx,hxy,hqx,hpx⟩ := hmeet
  have hx' := hX hx
  have hy' := hX hy
  have hq' := hA q (hB hq)
  constructor
  · intro hd
    have hpy : through a p y := by simpa [through] using (dvd_neg.mpr hd)
    exact hxy (unique_point (hA p hp).1 hq'.1 hne (hl p hp q (hB hq)) hx' hy'
      hpx hpy hqx (hb q hq))
  have hd : (q : ℤ) ∣ x-y := by simpa only [sub_sub_sub_cancel_right] using dvd_sub hqx (hb q hq)
  refine ⟨(x-y)/q, ?_, ?_⟩
  · rw [Int.ediv_mul_cancel hd, sub_sub_sub_cancel_right]
    simpa [through] using (dvd_neg.mpr hpx)
  · apply Nat.le_of_mul_le_mul_right _ hq'.1.pos
    rw [← Int.natAbs_natCast q, ← Int.natAbs_mul, Int.natAbs_natCast, Int.ediv_mul_cancel hd]
    rw [mem_Icc] at hx' hy'
    exact le_trans (by omega : (x-y).natAbs ≤ N) hq'.2

/-- Finite form. The set X may be any subset of [1,N] containing the
specified progressions. A small union forces a high moment. -/
theorem finite_bound {A : Finset ℕ} {a : ℕ → ℤ} {X : Finset ℤ} {P N K m : ℕ}
    (hX : X ⊆ Icc (1 : ℤ) N)
    (hcov : ∀ p ∈ A, ∀ x ∈ Icc (1 : ℤ) N, (p : ℤ) ∣ x - a p → x ∈ X)
    (hP : 52 ≤ P) (hK : 1 ≤ K)
    (hA : ∀ p ∈ A, p.Prime ∧ P ≤ p ∧ p ≤ P^2 ∧ 5*K*p ≤ N ∧ N ≤ 20*K*p)
    (hl : N ≤ P^2) (ht : #A ≤ m^26) (hm : 26 * #A ≤ m^2 * K)
    (hs : momentConstant * #A ^ 51 < m ^ 52 * K ^ 51) :
    #A * K ≤ #X * m := by
  by_contra! hsmall
  obtain ⟨y,hy,B,hB,hc,hgood⟩ := select_progressions A X (through a) hsmall
    (fun p hp => progression_size a (hA p hp).1.pos (hA p hp).2.2.2.1 (hcov p hp))
  have hprod (p) (hp : p ∈ A) (q) (hq : q ∈ A) : N ≤ p*q :=
    hl.trans (by rw [sq]; exact Nat.mul_le_mul (hA p hp).2.1 (hA q hq).2.1)
  let T (p : ℕ) := {q ∈ B | meets X a y p q}
  have lower : m ^ 2 * K ≤ ∑ p ∈ A, (#(T p) - 26) := by
    have hu : m * (2*K*m) ≤ ∑ p ∈ A, #(T p) := by
      calc
        _ = ∑ _q ∈ B, 2*K*m := by rw [sum_const, smul_eq_mul, hc]
        _ ≤ ∑ q ∈ B, #{p ∈ A | meets X a y p q} := by
          exact sum_le_sum fun q hq => many_meetings hK hX (hA q (hB hq)).1
            (fun p hp => ⟨(hA p hp).1, hprod p hp q (hB hq)⟩) (hgood q hq).2
        _ = _ := flip_count B A (fun q p => meets X a y p q)
    have he : ∑ p ∈ A, #(T p) ≤ (∑ p ∈ A, (#(T p) - 26)) + #A * 26 := by
      rw [← smul_eq_mul, ← sum_const, ← sum_add_distrib]
      exact sum_le_sum fun p _ => by omega
    nlinarith
  have ho : ∀ p ∈ A, ∀ q ∈ T p, ¬ (p : ℤ) ∣ a p - y ∧
      ∃ j : ℤ, (p : ℤ) ∣ a p - y - j * q ∧ j.natAbs ≤ 20*K := by
    intro p hp q hq
    exact offset hX (fun r hr => ⟨(hA r hr).1, (hA r hr).2.2.2.2⟩)
      hprod hB hy (fun r hr => (hgood r hr).1) hp (mem_filter.mp hq).1 (mem_filter.mp hq).2
  choose! j hj using fun p hp q hq => (ho p hp q hq).2
  have he : ∀ p ∈ A, ∃ b : ℤ, ¬ (p : ℤ) ∣ b ∧ ∀ q ∈ T p, (p : ℤ) ∣ b - j p q * q := by
    intro p hp
    by_cases h : (T p).Nonempty
    · obtain ⟨q,hq⟩ := h
      exact ⟨a p - y, (ho p hp q hq).1, fun r hr => (hj p hp r hr).1⟩
    · refine ⟨1, ?_, fun q hq => (h ⟨q, hq⟩).elim⟩
      exact_mod_cast (hA p hp).1.not_dvd_one
  rw [← hc] at lower ht hs
  exact hs.not_ge (moment_bound hP hK (fun p hp => ⟨(hA p hp).1, (hA p hp).2.1⟩)
    (fun q hq => ⟨(hA q (hB hq)).1, (hA q (hB hq)).2.2.1⟩)
    (fun p _ => filter_subset _ B) j he (fun p hp q hq => (hj p hp q hq).2) ht lower)

end TruthMines.Results.PrimeProgressionUnion
