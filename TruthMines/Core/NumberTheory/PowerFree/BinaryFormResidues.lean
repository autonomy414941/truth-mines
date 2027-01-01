module

public import TruthMines.Core.NumberTheory.PowerFree.BinaryFormMetrics
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Int.GCD

/-!
# Binary-form residue classes and primitive content

Coordinatewise integral congruence and residue representatives, primitive
content removal, divisibility of homogeneous values, and the original
square-divisor residue reduction.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.NumberTheory.PowerFree.BinaryForms

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree
open scoped Classical Topology

def congr (m : ℕ) (p q : Point) :=
  p.1 ≡ q.1 [ZMOD (m : ℤ)] ∧ p.2 ≡ q.2 [ZMOD (m : ℤ)]

def residue (m : ℕ) (p : Point) := (p.1 % m,p.2 % m + m)

def multiple (g : ℕ) (p : Point) : Point := (g*p.1,g*p.2)

variable {m g : ℕ} {p q : Point}

lemma same_residue : residue m p = residue m q ↔ congr m p q := by
  simp only [residue,Prod.mk.injEq,add_left_inj,congr,Int.ModEq]

lemma residue_congr (m : ℕ) (p : Point) : congr m (residue m p) p :=
  ⟨Int.mod_modEq ..,Int.add_modEq_right.trans (Int.mod_modEq ..)⟩

lemma residue_pos (hm : 0 < m) (p : Point) : 0 < (residue m p).2 :=
  add_pos_of_nonneg_of_pos (Int.emod_nonneg _ (by positivity)) (by positivity)

lemma residue_bound (hm : 0 < m) (p : Point) : ht (residue m p) ≤ 2*m := by
  have hp : (0 : ℤ) < m := by exact_mod_cast hm
  have h₁ := Int.emod_nonneg p.1 hp.ne'
  have h₂ := Int.emod_lt_of_pos p.1 hp
  have h₃ := Int.emod_nonneg p.2 hp.ne'
  have h₄ := Int.emod_lt_of_pos p.2 hp
  rw [ht,max_le_iff,residue]
  constructor <;> rw [abs_le] <;> norm_cast <;> omega

lemma congr.weaken {l : ℕ} (h : congr m p q) (hl : l ∣ m) : congr l p q :=
  ⟨h.1.of_dvd (by exact_mod_cast hl),h.2.of_dvd (by exact_mod_cast hl)⟩

lemma congr.form_dvd (h : congr m p q) (F : ℤ[X]) (n : ℕ) :
    m ∣ (form F n p).natAbs ↔ m ∣ (form F n q).natAbs := by
  have he : (form F n p : ZMod m) = (form F n q : ZMod m) := by
    rw [cast_form,cast_form,(ZMod.intCast_eq_intCast_iff ..).mpr h.1,
      (ZMod.intCast_eq_intCast_iff ..).mpr h.2]
  rw [← Int.natCast_dvd,← Int.natCast_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd,he]

lemma ht_multiple (g : ℕ) (p : Point) : ht (multiple g p) = (g : ℝ) * ht p := by
  simp only [ht,multiple,Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_nonneg (Nat.cast_nonneg g : (0 : ℝ) ≤ g),
    mul_max_of_nonneg _ _ (Nat.cast_nonneg _)]

lemma form_multiple (g : ℕ) (p : Point) (F : ℤ[X]) (n : ℕ) :
    form F n (multiple g p) = (g : ℤ)^n * form F n p :=
  bin_scale F n (g : ℤ) p.1 p.2

lemma remove_content (hp : 0 < p.2) : ∃ (g : ℕ) (q : Point),
    0 < g ∧ prim q ∧ p = multiple g q := by
  let g := p.1.gcd p.2
  have hg : 0 < g := Int.gcd_pos_of_ne_zero_right _ hp.ne'
  obtain ⟨a,ha⟩ := Int.gcd_dvd_left p.1 p.2
  obtain ⟨b,hb⟩ := Int.gcd_dvd_right p.1 p.2
  change p.1 = (g : ℤ)*a at ha
  change p.2 = (g : ℤ)*b at hb
  refine ⟨g,(a,b),hg,⟨?_,?_⟩,Prod.ext ha hb⟩
  · rw [hb] at hp
    exact pos_of_mul_pos_right hp (by positivity)
  have he : p.1.gcd p.2 = g := rfl
  rw [ha,hb,Int.gcd_mul_left,Int.natAbs_natCast] at he
  exact Nat.eq_of_mul_eq_mul_left hg (he.trans (mul_one g).symm)

lemma coprime_content (hp : prim p) (h : congr m (multiple g q) p) : m.Coprime g := by
  let d := m.gcd g
  have hd : (d : ℤ) ∣ g := by exact_mod_cast Nat.gcd_dvd_right m g
  have he := h.weaken (Nat.gcd_dvd_left m g)
  have h₁ : (d : ℤ) ∣ p.1 := he.1.dvd_iff.mp (dvd_mul_of_dvd_left hd _)
  have h₂ : (d : ℤ) ∣ p.2 := he.2.dvd_iff.mp (dvd_mul_of_dvd_left hd _)
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_gcd (Int.natCast_dvd.mp h₁)
    (Int.natCast_dvd.mp h₂)).trans hp.2.gcd_eq_one.dvd)

lemma reduce_residue {F : ℤ[X]} {n y : ℕ} (hp : prim p) (hy : 0 < y)
    (h : y^2 ∣ (form F n p).natAbs) : ∃ (g : ℕ) (q : Point),
    0 < g ∧ prim q ∧ y^2 ∣ (form F n q).natAbs ∧ residue (y^2) p = multiple g q := by
  obtain ⟨g,q,hg,hq,he⟩ := remove_content (residue_pos (pow_pos hy _) p)
  refine ⟨g,q,hg,hq,?_,he⟩
  have hh := residue_congr (y^2) p
  rw [he] at hh
  have ht := (hh.form_dvd F n).mpr h
  rw [form_multiple,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at ht
  exact ((coprime_content hp hh).pow_right _).dvd_of_dvd_mul_left ht

end TruthMines.Core.NumberTheory.PowerFree.BinaryForms
