import TruthMines.AbcCounting.Mazur

/-!
# Common divisors and radical constraints

If a modulus m divides gx, it also divides gcd(g,m)x. The part of
the divisibility condition lost upon division by g therefore costs
only gcd(g,m). Pairwise coprimality combines the three losses into a
single gcd. This is crucial when summing over g.
-/

open Filter Real Finset TruthMines.Core.NumberTheory

noncomputable section

namespace AbcCounting

def common (u : Signed) := Nat.gcd u.1.natAbs u.2.1.natAbs

def reduce (g : ℕ) (u : Signed) : Signed := (u.1 / g, u.2.1 / g, u.2.2 / g)

def dilate (g : ℕ) (u : Signed) : Signed := (g * u.1, g * u.2.1, g * u.2.2)

lemma common_pos {u : Signed} (h : Solution u) : 0 < common u :=
  Nat.gcd_pos_of_pos_left _ (magnitude_pos h).1

lemma recover {u : Signed} (h : Solution u) :
    dilate (common u) (reduce (common u) u) = u := by
  have ha : (common u : ℤ) ∣ u.1 := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hb : (common u : ℤ) ∣ u.2.1 := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have hc : (common u : ℤ) ∣ u.2.2 := by
    rw [eq_neg_of_add_eq_zero_right h.1]
    exact dvd_neg.mpr (dvd_add ha hb)
  exact Prod.ext (Int.mul_ediv_cancel' ha)
    (Prod.ext (Int.mul_ediv_cancel' hb) (Int.mul_ediv_cancel' hc))

lemma scaled_primitive {v : Signed} {g : ℕ} (hg : 0 < g) (hs : Solution (dilate g v))
    (he : common (dilate g v) = g) : Primitive v := by
  have hn : (g : ℤ) ≠ 0 := by positivity
  simp only [Solution, dilate, ← mul_add, mul_eq_zero, hn, false_or, ne_eq] at hs
  refine ⟨hs, ?_⟩
  simp only [common, dilate, Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_left] at he
  exact Nat.eq_of_mul_eq_mul_left hg (he.trans (mul_one _).symm)

lemma primitive_reduce {u : Signed} (h : Solution u) : Primitive (reduce (common u) u) :=
  scaled_primitive (common_pos h) (by rwa [recover h]) (by rw [recover h])

lemma peak_dilate (g : ℕ) (u : Signed) : peak (dilate g u) = g * peak u := by
  simp only [peak, dilate, Int.natAbs_mul, Int.natAbs_natCast, mul_max_of_nonneg _ _ (Nat.zero_le g)]

/-- The radical of the primitive entry costs only the lost part of the modulus. -/
lemma radical_after_division {g m x p : ℕ} (hg : 0 < g) (hx : 0 < x)
    (hm : m ∣ g * x) (hp : ABC.radical m ≤ p) :
    ABC.radical x * m ≤ p * Nat.gcd g m * x := by
  have hd : m ∣ Nat.gcd g m * x := by
    rw [← Nat.gcd_mul_right]
    exact Nat.dvd_gcd hm (dvd_mul_right _ _)
  obtain ⟨k,hk⟩ := hd
  have hn := Nat.mul_pos (Nat.gcd_pos_of_pos_left m hg) hx
  have hs : ABC.radical x ≤ ABC.radical (Nat.gcd g m * x) := by
    simp only [ABC.radical_eq]
    exact Nat.le_of_dvd (Nat.radical_pos _)
      (UniqueFactorizationMonoid.radical_dvd_radical (dvd_mul_left _ _) hn.ne')
  rw [hk] at hs hn
  have hk' : k ≠ 0 := right_ne_zero_of_mul hn.ne'
  have ht : ABC.radical k ≤ k := by rw [ABC.radical_eq]; exact Nat.radical_le_self_iff.mpr hk'
  calc
    _ ≤ p * k * m := Nat.mul_le_mul_right _ (hs.trans
      ((radical_submul _ _).trans (Nat.mul_le_mul hp ht)))
    _ = _ := by rw [mul_assoc p (Nat.gcd g m), hk]; ring

/-- Pairwise coprime divisibility constraints with small radicals. -/
structure Moduli where
  a : ℕ
  b : ℕ
  c : ℕ
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  ab : Nat.Coprime a b
  ac : Nat.Coprime a c
  bc : Nat.Coprime b c
  ra : ABC.radical a ≤ 2
  rb : ABC.radical b ≤ 3
  rc : ABC.radical c ≤ 5

namespace Moduli

def volume (M : Moduli) := M.a * M.b * M.c

lemma positive (M : Moduli) : 0 < M.volume := Nat.mul_pos (Nat.mul_pos M.ha M.hb) M.hc

def Member (M : Moduli) (X : ℝ) (u : Signed) : Prop :=
  Solution u ∧ (peak u : ℝ) ≤ X ∧ M.a ∣ u.1.natAbs ∧ M.b ∣ u.2.1.natAbs ∧ M.c ∣ u.2.2.natAbs

variable {M : Moduli} {X : ℝ} {u : Signed} {g : ℕ}

lemma costs (h : M.Member X (dilate g u)) (hg : 0 < g) (hu : Solution u) :
    ABC.radical u.1.natAbs * M.a ≤ 2 * Nat.gcd g M.a * u.1.natAbs ∧
    ABC.radical u.2.1.natAbs * M.b ≤ 3 * Nat.gcd g M.b * u.2.1.natAbs ∧
    ABC.radical u.2.2.natAbs * M.c ≤ 5 * Nat.gcd g M.c * u.2.2.natAbs := by
  obtain ⟨_,_,ha,hb,hc⟩ := h
  simp only [dilate, Int.natAbs_mul, Int.natAbs_natCast] at ha hb hc
  obtain ⟨h₁,h₂,h₃⟩ := magnitude_pos hu
  exact ⟨radical_after_division hg h₁ ha M.ra, radical_after_division hg h₂ hb M.rb,
    radical_after_division hg h₃ hc M.rc⟩

lemma product_cost (h : M.Member X (dilate g u)) (hg : 0 < g) (hu : Solution u) :
    productRad u * M.volume ≤ 30 * Nat.gcd g M.volume * peak u ^ 3 := by
  obtain ⟨ha,hb,hc⟩ := costs h hg hu
  have hp : productRad u ≤
      ABC.radical u.1.natAbs * ABC.radical u.2.1.natAbs * ABC.radical u.2.2.natAbs := by
    exact_mod_cast productRad_le u
  have hp' : u.1.natAbs * u.2.1.natAbs * u.2.2.natAbs ≤ peak u ^ 3 := by
    rw [pow_succ, sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul (le_max_left _ _)
      (le_max_of_le_right (le_max_left _ _))) (le_max_of_le_right (le_max_right _ _))
  apply (Nat.mul_le_mul_right M.volume hp).trans
  apply le_trans _ (Nat.mul_le_mul_left _ hp')
  rw [volume, (M.ac.mul_left M.bc).gcd_mul, M.ab.gcd_mul]
  convert Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc using 1 <;> ring

end Moduli

end AbcCounting
