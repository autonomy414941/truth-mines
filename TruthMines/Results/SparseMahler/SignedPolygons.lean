module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-!
# Signed sums of regular polygons

Represent integer-valued functions by linear combinations of indicators of
the sets of n-th roots of unity. Keep a bound on the sum of absolute values
of the coefficients throughout. Intersecting with one such set costs nothing
since intersections are given by gcd.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.SparseMahler

open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius

def polygon (n : ℕ) (z : ℂ) : ℤ := if z ^ n = 1 then 1 else 0

def Signed (f : ℂ → ℤ) (B : ℕ) : Prop :=
  ∃ (s : Finset ℕ) (c : ℕ → ℤ), (∀ n ∈ s, 0 < n) ∧ (∑ n ∈ s, (c n).natAbs ≤ B) ∧
    ∀ z, f z = ∑ n ∈ s, c n * polygon n z

namespace Signed

variable {f g : ℂ → ℤ} {B C : ℕ}

lemma mono (hf : Signed f B) (h : B ≤ C) : Signed f C := by
  obtain ⟨s,c,hs,hB,he⟩ := hf
  exact ⟨s,c,hs,hB.trans h,he⟩

lemma zero (B : ℕ) : Signed (fun _ ↦ 0) B := ⟨∅,fun _ ↦ 0, by simp⟩

lemma single {n : ℕ} (hn : 0 < n) (a : ℤ) :
    Signed (fun z ↦ a * polygon n z) a.natAbs := ⟨{n},fun _ ↦ a, by simp [hn]⟩

private lemma extend {s t : Finset ℕ} (c : ℕ → ℤ) (h : s ⊆ t) :
    ∃ b : ℕ → ℤ, (∑ n ∈ t, (b n).natAbs) = ∑ n ∈ s, (c n).natAbs ∧
      ∀ z, ∑ n ∈ t, b n * polygon n z = ∑ n ∈ s, c n * polygon n z := by
  refine ⟨fun n ↦ if n ∈ s then c n else 0, ?_, ?_⟩
  · rw [← sum_subset h (fun n _ hn ↦ by simp [hn])]
    exact sum_congr rfl fun n hn ↦ by simp [hn]
  · intro z
    rw [← sum_subset h (fun n _ hn ↦ by simp [hn])]
    exact sum_congr rfl fun n hn ↦ by simp [hn]

lemma add (hf : Signed f B) (hg : Signed g C) :
    Signed (fun z ↦ f z + g z) (B+C) := by
  obtain ⟨s,c,hs,hB,he⟩ := hf
  obtain ⟨t,d,ht,hC,he'⟩ := hg
  obtain ⟨a,ha,ha'⟩ := extend c (subset_union_left (s₂ := t) (s₁ := s))
  obtain ⟨b,hb,hb'⟩ := extend d (subset_union_right (s₂ := t) (s₁ := s))
  refine ⟨s ∪ t, fun n ↦ a n + b n, fun n hn ↦ (mem_union.mp hn).elim (hs n) (ht n), ?_, ?_⟩
  · apply (sum_le_sum (s := s ∪ t) fun n _ ↦ Int.natAbs_add_le (a n) (b n)).trans
    rw [sum_add_distrib, ha, hb]
    exact Nat.add_le_add hB hC
  · intro z
    simp only [add_mul, sum_add_distrib, ha', hb', he, he']

lemma neg (hf : Signed f B) : Signed (fun z ↦ -f z) B := by
  obtain ⟨s,c,hs,hB,he⟩ := hf
  exact ⟨s,fun n ↦ -c n,hs,by simpa using hB, fun z ↦ by simp [he, neg_mul]⟩

lemma sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℤ) (b : ι → ℕ)
    (h : ∀ i ∈ s, Signed (f i) (b i)) :
    Signed (fun z ↦ ∑ i ∈ s, f i z) (∑ i ∈ s, b i) := by
  induction s using Finset.induction_on with
  | empty => simpa using zero 0
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj ↦ h j (mem_insert_of_mem hj))

lemma sum_le {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℤ)
    (h : ∀ i ∈ s, Signed (f i) B) :
    Signed (fun z ↦ ∑ i ∈ s, f i z) (#s * B) := by
  simpa only [sum_const, smul_eq_mul] using sum s f (fun _ ↦ B) h

private lemma intersect (n l : ℕ) (z : ℂ) :
    polygon n z * polygon l z = polygon (n.gcd l) z := by
  simp only [polygon, ← orderOf_dvd_iff_pow_eq_one, Nat.dvd_gcd_iff]
  split_ifs <;> simp_all

lemma restrict (hf : Signed f B) {l : ℕ} :
    Signed (fun z ↦ f z * polygon l z) B := by
  obtain ⟨s,c,hs,hB,he⟩ := hf
  have hh (n : ℕ) (hn : n ∈ s) :=
    single (Nat.gcd_pos_of_pos_left l (hs n hn)) (c n)
  have heq : (fun z ↦ f z * polygon l z) =
      fun z ↦ ∑ n ∈ s, c n * polygon (n.gcd l) z := by
    funext z
    rw [he, sum_mul]
    exact sum_congr rfl fun n _ ↦ by rw [mul_assoc, intersect]
  rw [heq]
  exact (sum s _ (fun n ↦ (c n).natAbs) hh).mono hB

lemma choose (hf : Signed f B) (hg : Signed g B) (l : ℕ) :
    Signed (fun z ↦ if z ^ l = 1 then f z else g z) (3*B) := by
  have heq : (fun z ↦ if z ^ l = 1 then f z else g z) =
      fun z ↦ g z + (f z + -g z) * polygon l z := by
    funext z
    by_cases h : z ^ l = 1 <;> simp [polygon,h]
  rw [heq, show 3*B = B+(B+B) by omega]
  exact hg.add (hf.add hg.neg).restrict

end Signed

/-- Use ordinary Möbius inversion to select an exact order. -/
theorem signed_order {l : ℕ} (hl : 0 < l) {h : ℕ} (hh : 0 < h) (a : ℤ) :
    Signed (fun z ↦ if orderOf (z ^ l) = h then a else 0) (h * a.natAbs) := by
  let f (z : ℂ) (i : ℕ) := if orderOf (z ^ l) = i then a else 0
  let g (z : ℂ) (i : ℕ) := a * polygon (l*i) z
  have he (z : ℂ) (m : ℕ) (hm : 0 < m) : ∑ i ∈ m.divisors, f z i = g z m := by
    simp [f, g, polygon, pow_mul, ← orderOf_dvd_iff_pow_eq_one, Nat.mem_divisors, hm.ne']
  have heq : (fun z ↦ if orderOf (z ^ l) = h then a else 0) =
      fun z ↦ ∑ i ∈ h.divisors, (μ (h/i) * a) * polygon (l*i) z := by
    funext z
    have hc := (sum_eq_iff_sum_smul_moebius_eq.mp (he z)) h hh
    rw [Nat.sum_divisorsAntidiagonal' (fun i j ↦ μ i • g z j)] at hc
    simpa only [f,g,zsmul_eq_mul,Int.cast_id,mul_assoc] using hc.symm
  rw [heq]
  apply Signed.mono _ (Nat.mul_le_mul_right _ (Nat.card_divisors_le_self h))
  apply Signed.sum_le
  intro i hi
  refine (Signed.single (mul_pos hl (Nat.pos_of_mem_divisors hi)) _).mono ?_
  rw [Int.natAbs_mul]
  have hμ : (μ (h/i)).natAbs ≤ 1 := by
    have := abs_le.mp (abs_moebius_le_one (n := h/i))
    omega
  simpa only [one_mul] using Nat.mul_le_mul_right a.natAbs hμ

end TruthMines.Results.SparseMahler
