import Mathlib.Tactic.LinearCombination
import TruthMines.RadoBoundedness.PadicColoring

/-!
# Eleven-colour tables for ternary unit parts modulo 27

The signature of a positive integer records its 3-adic valuation modulo 4 and
its unit part modulo 27. A table lists the signatures in each of eleven colours.
The test below works after dividing a candidate solution by the least power of
3 in its three weighted terms. Each of the other terms is either zero modulo 27
or has exponent 0, 1, or 2, determined by its valuation modulo 4.
-/

set_option autoImplicit false

namespace TruthMines.RadoBoundedness.TernarySignatures

abbrev Table := List (List ℕ)

private def row (T : Table) (k : ℕ) : List ℕ := T.getD k []

private def covered (T : Table) : Bool :=
  (List.range 4).all fun v => (List.range 27).all fun u =>
    u % 3 == 0 || (List.range 11).any fun k => (row T k).contains (27 * v + u)

private def safe (x y z : ℕ) : Bool :=
  x % 27 != 0 && (x + y) % 27 != 0 && (x + z) % 27 != 0 && (x + y + z) % 27 != 0

private def pow3Mod4 : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 9
  | _ => 27

private def weight (source target : ℕ) : ℕ := pow3Mod4 ((target + 4 - source % 4) % 4)

private def atMinimum (i x j y k z : ℕ) : Bool :=
  safe x (weight i j * y) (weight i k * z)

private def compatible (B C x y z : ℕ) : Bool :=
  let i := x / 27 + 1
  let j := y / 27 + 1
  let k := z / 27
  let X := x % 27
  let Y := B * (y % 27)
  let Z := C * (z % 27)
  atMinimum i X j Y k Z && atMinimum j Y i X k Z && atMinimum k Z i X j Y

def check (B C : ℕ) (T : Table) : Bool :=
  covered T && (List.range 11).all fun k =>
    let S := row T k
    S.all fun x => S.all fun y => S.all fun z => compatible B C x y z

private lemma cover_spec {T : Table} (h : covered T = true) {v u : ℕ} (hu : ¬ 3 ∣ u) :
    ∃ k : Fin 11, 27 * (v % 4) + u % 27 ∈ row T k.val := by
  simp only [covered, List.all_eq_true, List.mem_range] at h
  have hc := h (v % 4) (by omega) (u % 27) (by omega)
  have h0 : u % 27 % 3 ≠ 0 := by
    rw [Nat.mod_mod_of_dvd u (by decide : 3 ∣ 27)]
    exact fun h => hu (Nat.dvd_of_mod_eq_zero h)
  simp only [Bool.or_eq_true, beq_iff_eq, h0, false_or, List.any_eq_true,
    List.mem_range, List.contains_iff_mem] at hc
  obtain ⟨k, hk, hmem⟩ := hc
  exact ⟨⟨k, hk⟩, hmem⟩

private lemma safe_spec {x y z : ℕ} (h : safe x y z = true) {Y Z : ZMod 27}
    (hy : Y = 0 ∨ Y = y) (hz : Z = 0 ∨ Z = z) : (x : ZMod 27) + Y + Z ≠ 0 := by
  simp only [safe, Bool.and_eq_true, bne_iff_ne] at h
  have cast_nonzero (n : ℕ) (hn : n % 27 ≠ 0) : (n : ZMod 27) ≠ 0 := by
    intro h0
    apply hn
    simpa using (ZMod.natCast_eq_natCast_iff' n 0 27).mp (by simpa using h0)
  rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
  · simpa using cast_nonzero x h.1.1.1
  · simpa using cast_nonzero (x + z) h.1.2
  · simpa using cast_nonzero (x + y) h.1.1.2
  · simpa using cast_nonzero (x + y + z) h.2

private lemma weight_spec {i j d : ℕ} (h : (i + d) % 4 = j % 4) :
    (3 : ZMod 27) ^ d = 0 ∨ (3 : ZMod 27) ^ d = weight i j := by
  by_cases hd : d < 3
  · right
    have he : (j + 4 - i % 4) % 4 = d := by omega
    rw [weight, he]
    match d, hd with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | _ + 3, hd => omega
  · left
    obtain ⟨k, rfl⟩ : ∃ k, d = 3 + k := ⟨d - 3, by omega⟩
    rw [pow_add, show (3 : ZMod 27) ^ 3 = 0 by decide, zero_mul]

private lemma minimum_spec {i j k x y z d e : ℕ} (h : atMinimum i x j y k z = true)
    (hd : (i + d) % 4 = j % 4) (he : (i + e) % 4 = k % 4) :
    (x : ZMod 27) + 3 ^ d * y + 3 ^ e * z ≠ 0 := by
  apply safe_spec h
  · rcases weight_spec hd with h0 | h1
    · exact Or.inl (by rw [h0, zero_mul])
    · exact Or.inr (by rw [h1, Nat.cast_mul])
  · rcases weight_spec he with h0 | h1
    · exact Or.inl (by rw [h0, zero_mul])
    · exact Or.inr (by rw [h1, Nat.cast_mul])

private lemma normalize {a b c : ℤ} {i j k m : ℕ} (hi : m ≤ i) (hj : m ≤ j) (hk : m ≤ k)
    (h : (3 : ℤ) ^ i * a + 3 ^ j * b + 3 ^ k * c = 0) :
    (3 : ZMod 27) ^ (i-m) * (a : ZMod 27) + 3 ^ (j-m) * b + 3 ^ (k-m) * c = 0 := by
  have hh : (3 : ℤ) ^ (i-m) * a + 3 ^ (j-m) * b + 3 ^ (k-m) * c = 0 := by
    have hmul : (3 : ℤ) ^ m * (3 ^ (i-m) * a + 3 ^ (j-m) * b + 3 ^ (k-m) * c) = 0 := by
      simpa [mul_add, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hi, Nat.add_sub_of_le hj,
        Nat.add_sub_of_le hk] using h
    exact (mul_eq_zero.mp hmul).resolve_left (by positivity)
  exact_mod_cast congrArg (Int.cast : ℤ → ZMod 27) hh

/-- A checked table applies to every lift of its normalized coefficient units and
every pair of coefficient valuations in the given residue classes. -/
theorem avoids_of_check {B C : ℕ} {T : Table} (hT : check B C T = true)
    {r s : ℕ} (hrs : r % 4 = (s + 1) % 4) {a b c : ℤ} {t : ZMod 27}
    (ha : t * a = 1) (hb : t * b = B) (hc : t * c = C) :
    AvoidsThree ((3 : ℤ) ^ r * a) (3 ^ r * b) (3 ^ s * c) 11 := by
  classical
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hT
  let v (n : ℕ) := n.factorization 3
  let u (n : ℕ) := n / 3 ^ v n
  let sig (n : ℕ) := 27 * (v n % 4) + u n % 27
  have split (n : ℕ) : n = 3 ^ v n * u n := (Nat.ordProj_mul_ordCompl_eq_self n 3).symm
  have chooseColour (n : ℕ) (hn : 0 < n) : ∃ k : Fin 11, sig n ∈ row T k.val :=
    cover_spec hT.1 (Nat.not_dvd_ordCompl (by decide : Nat.Prime 3) hn.ne')
  let col (n : ℕ) : Fin 11 := if hn : 0 < n then (chooseColour n hn).choose else 0
  have mem (n : ℕ) (hn : 0 < n) : sig n ∈ row T (col n).val := by
    simpa [col, hn] using (chooseColour n hn).choose_spec
  refine ⟨col, fun x y z hx hy hz hxy hyz heq => ?_⟩
  have hmy := mem y hy
  have hmz := mem z hz
  rw [← hxy] at hmy
  rw [← hyz, ← hxy] at hmz
  have hs := hT.2 (col x).val (col x).isLt (sig x) (mem x hx) (sig y) hmy (sig z) hmz
  have sd (n : ℕ) : sig n / 27 = v n % 4 := by dsimp [sig]; omega
  have sm (n : ℕ) : sig n % 27 = u n % 27 := by dsimp [sig]; omega
  simp only [compatible, sd, sm, Bool.and_eq_true] at hs
  have hEq : (3 : ℤ) ^ (r + v x) * (a * u x) + 3 ^ (r + v y) * (b * u y) +
      3 ^ (s + v z) * (c * u z) = 0 := by
    have fx := congrArg (fun n : ℕ => (n : ℤ)) (split x)
    have fy := congrArg (fun n : ℕ => (n : ℤ)) (split y)
    have fz := congrArg (fun n : ℕ => (n : ℤ)) (split z)
    push_cast at fx fy fz
    rw [fx, fy, fz] at heq
    ring_nf at heq ⊢
    exact heq
  have reduced (m : ℕ) (hx' : m ≤ r + v x) (hy' : m ≤ r + v y) (hz' : m ≤ s + v z) :
      (3 : ZMod 27) ^ (r + v x - m) * (u x) +
      3 ^ (r + v y - m) * (B * (u y)) + 3 ^ (s + v z - m) * (C * (u z)) = 0 := by
    have H := normalize hx' hy' hz' hEq
    push_cast at H
    linear_combination t * H - 3 ^ (r + v x - m) * (u x : ZMod 27) * ha -
      3 ^ (r + v y - m) * (u y : ZMod 27) * hb - 3 ^ (s + v z - m) * (u z : ZMod 27) * hc
  by_cases hx' : r + v x ≤ r + v y ∧ r + v x ≤ s + v z
  · have bad := minimum_spec (d := r + v y - (r + v x)) (e := s + v z - (r + v x))
      hs.1.1 (by omega) (by omega)
    simpa using bad (by simpa using reduced (r + v x) le_rfl hx'.1 hx'.2)
  by_cases hy' : r + v y ≤ r + v x ∧ r + v y ≤ s + v z
  · have bad := minimum_spec (d := r + v x - (r + v y)) (e := s + v z - (r + v y))
      hs.1.2 (by omega) (by omega)
    apply bad
    simpa [add_comm, add_assoc, add_left_comm] using reduced (r + v y) hy'.1 le_rfl hy'.2
  have hz' : s + v z ≤ r + v x ∧ s + v z ≤ r + v y := by omega
  have bad := minimum_spec (d := r + v x - (s + v z)) (e := r + v y - (s + v z))
    hs.2 (by omega) (by omega)
  apply bad
  simpa [add_comm, add_assoc, add_left_comm] using reduced (s + v z) hz'.1 hz'.2 le_rfl

end TruthMines.RadoBoundedness.TernarySignatures
