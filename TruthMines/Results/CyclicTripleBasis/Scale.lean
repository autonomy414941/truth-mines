module

public import TruthMines.Results.CyclicTripleBasis.Window

/-! # A common scale for all the linear maps in one block -/

@[expose] public section

open Finset Matrix

namespace TruthMines.Results.CyclicTripleBasis

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def complexity (M : Matrix ι ι ℤ) := max (loss M) M.det.natAbs

lemma det_dvd_factorial (M : Matrix ι ι ℤ) {C : ℕ} (hM : M.det ≠ 0)
    (hc : complexity M ≤ C) : M.det ∣ (C.factorial : ℤ) :=
  Int.natAbs_dvd.mp (Int.natCast_dvd_natCast.mpr
    (Nat.dvd_factorial (Int.natAbs_pos.mpr hM) (le_of_max_le_right hc)))

/-- Digits have length N. A row modulus can vary by K around P. -/
structure Scale (C R : ℕ) where
  N : ℕ
  P : ℕ
  K : ℕ
  kpos : 0 < K
  npos : 0 < N
  cpos : 0 < C
  bound : R * K ≤ N
  center : P = N + C * K
  cop : Nat.Coprime C.factorial P

namespace Scale

variable {C R : ℕ} (s : Scale C R)

def Row (m : ℕ) : Prop :=
  |(m : ℤ) - s.P| ≤ s.K ∧ (C.factorial : ℤ) ∣ (m : ℤ) - s.P

def PrimeRow (m : ℕ) : Prop :=
  Nat.Prime m ∧ C.factorial < m ∧ |(m : ℤ) - s.P| < s.K ∧
  (C.factorial : ℤ) ∣ (m : ℤ) - s.P

variable {s} {m : ℕ}

lemma PrimeRow.row (h : s.PrimeRow m) : s.Row m :=
  ⟨h.2.2.1.le, h.2.2.2⟩

lemma PrimeRow.above (h : s.PrimeRow m) : s.N < m := by
  have ha := abs_lt.mp h.2.2.1
  have hb := s.center
  have hc := Nat.le_mul_of_pos_left s.K s.cpos
  omega

lemma PrimeRow.below (h : s.PrimeRow m) : m < s.N + (C + 1) * s.K := by
  have ha := abs_lt.mp h.2.2.1
  have hb := s.center
  rw [add_mul, one_mul]
  omega

lemma PrimeRow.pred (h : s.PrimeRow m) : |((m - 1 : ℕ) : ℤ) - s.P| ≤ s.K := by
  have := abs_lt.mp h.2.2.1
  rw [abs_le]
  omega

lemma PrimeRow.coprime {n : ℕ} (h : s.PrimeRow m) (g : s.PrimeRow n)
    (hne : m ≠ n) : m.Coprime n :=
  (Nat.coprime_primes h.1 g.1).mpr hne

lemma PrimeRow.coprime_pred {n : ℕ} (h : s.PrimeRow m) (g : s.PrimeRow n)
    (hr : 2 ≤ R) : m.Coprime (n - 1) := by
  have h1 := abs_lt.mp h.2.2.1
  have h2 := abs_lt.mp g.2.2.1
  have h3 := s.center
  have h4 := (Nat.mul_le_mul_right s.K hr).trans s.bound
  have h5 := Nat.le_mul_of_pos_left s.K s.cpos
  have hkpos := s.kpos
  have hn := g.1.two_le
  have hodd (p : ℕ) (hp : s.PrimeRow p) : Odd p := by
    apply hp.1.odd_of_ne_two
    have := hp.above
    omega
  obtain ⟨u, hu⟩ := hodd m h
  obtain ⟨v, hv⟩ := hodd n g
  apply h.1.coprime_iff_not_dvd.mpr
  rintro ⟨k, hk⟩
  rcases k with _ | _ | k
  · simp at hk
    omega
  · simp at hk
    omega
  · change n - 1 = m * (k + 2) at hk
    have hb : m * 2 ≤ n - 1 := hk.symm ▸ (Nat.mul_le_mul_left m (show 2 ≤ k + 2 by omega))
    omega

variable (s) in
theorem decode (M : Matrix ι ι ℤ) (hM : M.det ≠ 0)
    (hc : complexity M ≤ C) (m : ι → ℕ)
    (hm : ∀ j, s.Row (m j) ∨ (|(m j : ℤ) - s.P| ≤ s.K ∧
        ∃ z, M *ᵥ z = Pi.single j (1 : ℤ)))
    (x : ι → ℤ) (hx : ∀ i, |x i| < s.N)
    (he : ∀ i, (m i : ℤ) ∣ (M *ᵥ x) i) : x = 0 := by
  have hd := det_dvd_factorial M hM hc
  apply window_kernel M s.P s.K s.N m hM
    (s.cop.isCoprime.of_isCoprime_of_dvd_left hd) _ _ _ x hx he
  · intro i j
    rcases hm j with hj | hj
    · exact dvd_mul_of_dvd_right (dvd_trans hd hj.2) _
    · exact dvd_mul_of_dvd_left (dvd_adj_of_column M j hj.2 i) _
  · intro j
    exact (hm j).elim And.left And.left
  · rw [s.center]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (le_of_max_le_left hc)) _

end Scale

end TruthMines.Results.CyclicTripleBasis
