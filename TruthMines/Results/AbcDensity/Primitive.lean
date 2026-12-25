module

public import TruthMines.Results.AbcDensity.Sieve

/-!
# Primitive triples with exclusions on the quotients

Use exponent one for primes dividing the index and exponent two for
all primes in a chosen finite interval. The first condition, together
with coprime parameters, guarantees primitivity. Both conditions will
be used to read the prescribed powers back from the output triple.
-/

@[expose] public section

open Finset TruthMines.Core.NumberTheory.AbcCounting

namespace TruthMines.Results.AbcDensity

def passes (t : Finset Pair) (n : ℕ) : Prop := ∀ j ∈ t, ¬ j.1^j.2 ∣ n

def fits (d : ℕ) (t : Finset Pair) (m : ℕ) : Prop :=
  ∃ n : ℕ, m = d * n ∧ passes t n

noncomputable def price (t : Finset Pair) (Z : ℝ) : ℝ :=
  ∑ j ∈ t, (1 / (j.1:ℝ)^j.2 + 1/Z)

def fail (Q S : ℕ) (x : Point) (t : Finset Pair) : Finset Pair :=
  t.biUnion fun j => bad Q S x (j.1^j.2)

lemma fail_cost {Q S : ℕ} {Z : ℝ} (hZ : 0 < Z) (hQ : Z ≤ Q) (hS : Z ≤ S)
    {x : Point} (hx : Free x) {t : Finset Pair} (ht : ∀ j ∈ t, j.1.Prime) :
    (#(fail Q S x t) : ℝ) ≤ (Q:ℝ)*S*price t Z := by
  rw [price, mul_sum]
  apply union_bound (t := t) (fun j => bad Q S x (j.1^j.2))
  · intro i hi; exact mem_biUnion.mp hi
  · intro j hj; exact bad_cost hZ hQ hS hx (ht j hj) j.2

lemma pass_of_not_fail {Q S : ℕ} {i : Pair} (hi : i ∈ rect Q S) {x : Point}
    {t : Finset Pair} (h : i ∉ fail Q S x t) : passes t (value x i).natAbs := by
  intro j hj hd
  exact h (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hi,Int.natCast_dvd.mpr hd⟩⟩)

lemma exists_many {Q S : ℕ} {Z : ℝ} (hZ : 0 < Z) (hQ : Z ≤ Q) (hS : Z ≤ S)
    {t : Finset Pair} (ht : ∀ j ∈ t, j.1.Prime) (hc : price t Z ≤ 1/20)
    {x y z : Point} (hx : Free x) (hy : Free y) (hz : Free z) :
    ∃ r : Finset Pair, (Q:ℝ)*S ≤ 10*(#r:ℝ) ∧ ∀ i ∈ r, i ∈ rect Q S ∧
      Nat.Coprime i.1 i.2 ∧ passes t (value x i).natAbs ∧ passes t (value y i).natAbs ∧
      passes t (value z i).natAbs := by
  let d := (rect Q S).filter fun i => ¬ Nat.Coprime i.1 i.2
  let b := d ∪ (fail Q S x t ∪ (fail Q S y t ∪ fail Q S z t))
  refine ⟨rect Q S \ b, ?_, ?_⟩
  · have hb : #b ≤ #d + (#(fail Q S x t) + (#(fail Q S y t) + #(fail Q S z t))) :=
      (card_union_le ..).trans (Nat.add_le_add_left ((card_union_le ..).trans
        (Nat.add_le_add_left (card_union_le ..) _)) _)
    have h : Q*S ≤ #(rect Q S \ b) +
        (#d + (#(fail Q S x t) + (#(fail Q S y t) + #(fail Q S z t)))) := by
      rw [← card_rect]
      exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_left hb _)
    have h' : (Q:ℝ)*S ≤ (#(rect Q S \ b):ℝ) +
        (#d + (#(fail Q S x t) + (#(fail Q S y t) + (#(fail Q S z t):ℝ)))) := by
      exact_mod_cast h
    have hd : (#d:ℝ) ≤ (Q:ℝ)*S*(3/4) := coprime_cost Q S
    linarith only [h',hd,fail_cost hZ hQ hS hx ht,fail_cost hZ hQ hS hy ht,
      fail_cost hZ hQ hS hz ht, mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (Q:ℝ)*S)]
  · intro i hi
    obtain ⟨hr,hb⟩ := mem_sdiff.mp hi
    simp only [b,d,mem_union,mem_filter,hr,true_and,not_or,not_not] at hb
    exact ⟨hr,hb.1,pass_of_not_fail hr hb.2.1,pass_of_not_fail hr hb.2.2.1,
      pass_of_not_fail hr hb.2.2.2⟩

namespace Level

def Covers (M : Level) (t : Finset Pair) : Prop :=
  t.Nonempty ∧ ∀ p : ℕ, p.Prime → p ∣ M.index → (p,1) ∈ t

def Good (M : Level) (t : Finset Pair) (u : Signed) : Prop :=
  Primitive u ∧ fits M.a t u.1.natAbs ∧ fits M.b t u.2.1.natAbs ∧ fits M.c t u.2.2.natAbs

variable {M : Level} {t : Finset Pair} {i : Pair} {u v : Point}

private lemma nonzero {x : ℤ} {d : ℕ} (ht : t.Nonempty) (hd : 0 < d)
    (hx : passes t x.natAbs) : (d:ℤ)*x ≠ 0 := by
  obtain ⟨j,hj⟩ := ht
  have hn : x ≠ 0 := by rintro rfl; exact hx j hj (by simp)
  exact mul_ne_zero (by positivity) hn

private lemma clean {n : ℕ} (ht : M.Covers t) (hn : passes t n) {p : ℕ}
    (hp : p.Prime) (hd : p ∣ M.index) : ¬ p ∣ n := by
  simpa using hn (p,1) (ht.2 p hp hd)

lemma Forms.coprime (f : M.Forms) (ht : M.Covers t) (hi : Nat.Coprime i.1 i.2)
    (hx : passes t (value f.x i).natAbs) (hy : passes t (value f.y i).natAbs) :
    Nat.Coprime (f.point i).1.natAbs (f.point i).2.1.natAbs := by
  simp only [point, Int.natAbs_mul, Int.natAbs_natCast]
  apply Nat.coprime_of_dvd'
  intro p hp ha hb
  have hn : p ∣ M.index := by
    rcases hp.dvd_mul.mp ha with h | h
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
    rcases hp.dvd_mul.mp hb with k | k
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right k _) _
    have hl := common_dvd_det hi (x := f.x) (y := f.y) (Int.natCast_dvd.mpr h)
      (Int.natCast_dvd.mpr k)
    rw [det_nat f.xy] at hl
    exact dvd_mul_of_dvd_right hl _
  have h₁ := (hp.dvd_mul.mp ha).resolve_right (clean ht hx hp hn)
  have h₂ := (hp.dvd_mul.mp hb).resolve_right (clean ht hy hp hn)
  exact M.ab.gcd_eq_one ▸ Nat.dvd_gcd h₁ h₂

lemma Basis.good (h : M.Basis u v) (ht : M.Covers t) (hi : Nat.Coprime i.1 i.2)
    (hx : passes t (value h.forms.x i).natAbs) (hy : passes t (value h.forms.y i).natAbs)
    (hz : passes t (value h.forms.z i).natAbs) : M.Good t (h.forms.point i) := by
  refine ⟨⟨⟨?_,nonzero ht.1 M.ha hx,nonzero ht.1 M.hb hy,nonzero ht.1 M.hc hz⟩,
    h.forms.coprime ht hi hx hy⟩, ⟨_,?_,hx⟩,⟨_,?_,hy⟩,⟨_,?_,hz⟩⟩
  · rw [h.point]; dsimp; ring
  all_goals simp only [Forms.point, Int.natAbs_mul, Int.natAbs_natCast]

end Level
end TruthMines.Results.AbcDensity
