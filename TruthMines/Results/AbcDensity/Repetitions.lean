module

public import TruthMines.Results.AbcDensity.Slopes
public import TruthMines.Results.AbcDensity.Euler

/-!
# The modulus forced by repetitions

Condition on each integer n divided by its radical. If this quotient
equals u, then u times the radical of u divides n. This extra radical
is essential for the secondary term.
-/

@[expose] public section

open Real Finset TruthMines.Core.NumberTheory.AbcCounting TruthMines.Core.NumberTheory ABC.Effective

noncomputable section

namespace TruthMines.Results.AbcDensity

variable {m n : ℕ} {u t : RawTriple} {a b c Y X : ℝ}

def excess (n : ℕ) := n / ABC.radical n
def modulus (m : ℕ) := m * ABC.radical m
def repeats (t : RawTriple) : RawTriple := (excess t.1, excess t.2.1, excess t.2.2)
def moduli (u : RawTriple) : RawTriple := (modulus u.1, modulus u.2.1, modulus u.2.2)

lemma excess_radical (n : ℕ) : excess n * ABC.radical n = n := by
  rw [excess,ABC.radical_eq]
  exact Nat.div_mul_cancel UniqueFactorizationMonoid.radical_dvd_self

lemma excess_pos (hn : 0 < n) : 0 < excess n := by
  have he := excess_radical n
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h,zero_mul] at he
  exact hn.ne he

lemma excess_le (n : ℕ) : excess n ≤ n := Nat.div_le_self ..

lemma modulus_dvd (hn : 0 < n) : modulus (excess n) ∣ n := by
  have he : excess n ∣ n := ⟨_,(excess_radical n).symm⟩
  have hd : ABC.radical (excess n) ∣ ABC.radical n := by
    simp only [ABC.radical_eq]
    exact UniqueFactorizationMonoid.radical_dvd_radical he hn.ne'
  exact (Nat.mul_dvd_mul_left _ hd).trans (dvd_of_eq (excess_radical _))

lemma moduli_dvd (ht : Admissible t) : divides (moduli (repeats t)) t :=
  ⟨modulus_dvd ht.1,modulus_dvd ht.2.1,modulus_dvd (sum_pos ht)⟩

lemma radical_split (ht : Admissible t) :
    rad t = ABC.radical t.1 * ABC.radical t.2.1 * ABC.radical t.2.2 := by
  have ha : t.1.Coprime t.2.2 := by
    rw [← ht.2.2.1,Nat.coprime_self_add_right]
    exact ht.2.2.2
  have hb : t.2.1.Coprime t.2.2 := by
    rw [← ht.2.2.1,Nat.coprime_add_self_right]
    exact ht.2.2.2.symm
  simp only [rad,ABC.radical_eq]
  rw [UniqueFactorizationMonoid.radical_mul (Nat.coprime_iff_isRelPrime.mp (ha.mul_left hb)),
    UniqueFactorizationMonoid.radical_mul (Nat.coprime_iff_isRelPrime.mp ht.2.2.2)]

def radicals (u : RawTriple) : RawTriple :=
  (ABC.radical u.1, ABC.radical u.2.1, ABC.radical u.2.2)

lemma repeat_split (u : RawTriple) :
    volume (repeats u) * volume (radicals u) = volume u := by
  simp only [volume,repeats,radicals]
  rw [show excess u.1 * excess u.2.1 * excess u.2.2 *
      (ABC.radical u.1 * ABC.radical u.2.1 * ABC.radical u.2.2) =
    excess u.1 * ABC.radical u.1 * (excess u.2.1 * ABC.radical u.2.1) *
      (excess u.2.2 * ABC.radical u.2.2) by ring]
  simp only [excess_radical]

lemma repeats_volume (ht : Admissible t) : volume (repeats t) * rad t = volume t := by
  rw [radical_split ht]
  exact repeat_split t

lemma area_volume (ht : Admissible t) :
    area t * (t.2.2:ℝ) = (volume (repeats t):ℝ) * rad t := by
  rw [← Nat.cast_mul,repeats_volume ht]
  simp only [area,volume,Nat.cast_mul]

def cube (N : ℕ) : Finset RawTriple := Icc 1 N ×ˢ Icc 1 N ×ˢ Icc 1 N

lemma in_cube (ht : Admissible t) (hx : (t.2.2:ℝ) ≤ X) : repeats t ∈ cube ⌊X⌋₊ := by
  have hh := Nat.le_floor hx
  have he := ht.2.2.1
  simp only [cube,repeats,mem_product,mem_Icc]
  exact ⟨⟨excess_pos ht.1,(excess_le _).trans (by omega)⟩,
    ⟨excess_pos ht.2.1,(excess_le _).trans (by omega)⟩,
    ⟨excess_pos (sum_pos ht),(excess_le _).trans hh⟩⟩

lemma cube_pos (hu : u ∈ cube n) : 0 < u.1 ∧ 0 < u.2.1 ∧ 0 < u.2.2 := by
  simp only [cube,mem_product,mem_Icc] at hu
  exact ⟨hu.1.1,hu.2.1.1,hu.2.2.1⟩

def allowance (a b c Y : ℝ) (u : RawTriple) :=
  Y * (u.1:ℝ)^(1-a) * (u.2.1:ℝ)^(1-b) * (u.2.2:ℝ)^(1-c)

lemma moduli_pos (hu : u ∈ cube n) : 0 < volume (moduli u) := by
  obtain ⟨ha,hb,hc⟩ := cube_pos hu
  exact mul_pos (mul_pos (mul_pos ha (rad_pos _)) (mul_pos hb (rad_pos _))) (mul_pos hc (rad_pos _))

lemma allowance_div (hu : u ∈ cube n) :
    allowance a b c Y u / (volume (moduli u) : ℝ) =
      Y * mass a u.1 * mass b u.2.1 * mass c u.2.2 := by
  obtain ⟨ha,hb,hc⟩ := cube_pos hu
  simp only [allowance,volume,moduli,modulus,Nat.cast_mul,mass,
    rpow_sub (Nat.cast_pos.mpr ha),rpow_sub (Nat.cast_pos.mpr hb),
    rpow_sub (Nat.cast_pos.mpr hc),rpow_one]
  field_simp

end TruthMines.Results.AbcDensity
