module

public import TruthMines.Results.RationalTwists.PolynomialTests
public import TruthMines.Core.NumberTheory.PowerFree.ExactExtraction

/-!
# Local tests for a primitive point and its exact square factor

Once y² is the largest square dividing the value, every common
divisor of the coordinates divides y. In particular a candidate
for a second representation needs only finitely many local tests,
even when the linear map giving it is singular.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.BinaryForms
open scoped Classical Topology

noncomputable section

namespace RationalTwists

variable {F : ℤ[X]} {n y : ℕ} {p q : Point}

def noCommon (T : ℕ) (p : Point) :=
  ¬∃ g ∈ Icc 2 T, (g : ℤ) ∣ p.1 ∧ (g : ℤ) ∣ p.2

lemma prim_noCommon (hp : prim p) (T : ℕ) : noCommon T p := by
  rintro ⟨g,hg,h₁,h₂⟩
  have h := Nat.dvd_gcd (Int.natCast_dvd.mp h₁) (Int.natCast_dvd.mp h₂)
  rw [hp.2.gcd_eq_one,Nat.dvd_one] at h
  have h' := (mem_Icc.mp hg).1
  omega

lemma noCommon_small {g T : ℕ} (h : noCommon T (multiple g p)) (hg : 0 < g) (ht : g ≤ T) :
    g = 1 := by
  by_contra he
  exact h ⟨g,mem_Icc.mpr ⟨by omega,ht⟩,dvd_mul_right ..,dvd_mul_right ..⟩

lemma prim_local (hn : 2 ≤ n) (hy : 0 < y) (hp : 0 < p.2)
    (he : Exact 2 y (form F n p).natAbs) : prim p ↔ noCommon y p := by
  refine ⟨fun h => prim_noCommon h _,?_⟩
  obtain ⟨g,q,hg,hq,rfl⟩ := remove_content hp
  intro h
  have hdiv : g^2 ∣ (form F n (multiple g q)).natAbs := by
    rw [form_multiple,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ hn) _
  have hle := Nat.le_of_dvd hy (square_divides hy he hdiv)
  rw [noCommon_small h hg hle]
  simpa [multiple] using hq

lemma noCommon_of_congr {T : ℕ} (h : congr T.factorial p q) : noCommon T p ↔ noCommon T q := by
  apply not_congr
  apply exists_congr
  intro g
  apply and_congr_right
  intro hg
  have hg' := mem_Icc.mp hg
  have he := h.weaken (Nat.dvd_factorial (by omega : 0 < g) hg'.2)
  exact and_congr he.1.dvd_iff he.2.dvd_iff

lemma stable_noCommon (T : ℕ) : Stable (fun _ => noCommon T) :=
  Stable.of_congr (Nat.factorial_pos T) (fun _ _ _ _ _ _ h => noCommon_of_congr h)

def noExtra (F : ℤ[X]) (n y T : ℕ) (p : Point) :=
  ¬∃ l ∈ Icc 2 T, (y*l)^2 ∣ (form F n p).natAbs

lemma exact_noExtra (hy : 0 < y) (h : Exact 2 y (form F n p).natAbs) (T : ℕ) :
    noExtra F n y T p := by
  rintro ⟨l,hl,hd⟩
  have hle := Nat.le_of_dvd hy (square_divides hy h hd)
  have he : y < y*l := by simpa using Nat.mul_lt_mul_of_pos_left (mem_Icc.mp hl).1 hy
  exact he.not_ge hle

lemma stable_noExtra (F : ℤ[X]) (n : ℕ) (hy : 0 < y) (T : ℕ) :
    Stable (fun _ => noExtra F n y T) := by
  apply Stable.not
  apply Stable.any
  intro l hl
  have hl' : 0 < l := lt_of_lt_of_le (by decide : 0 < 2) (mem_Icc.mp hl).1
  exact Stable.of_congr (by positivity : 0 < (y*l)^2) (fun _ _ _ _ _ _ h => h.form_dvd F n)

end RationalTwists
