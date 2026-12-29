module

public import TruthMines.Results.SquarefreeBoxes.Output

/-!
# Separating a squarefree divisor along a resultant

The common part of the divisor is supported on the resultant. The
remaining part is coprime to the slope at the chosen point.
-/

@[expose] public section

open Polynomial
noncomputable section
namespace SquarefreeBoxes

def Resultant (f : ℤ[X]) (D : ℤ) : Prop :=
  ∀ n : ℕ, ∃ u v : ℤ, u * f.eval (n : ℤ) + v * (derivative f).eval (n : ℤ) = D

def Large (f : ℤ[X]) (Z : ℝ) (n : ℕ) : Prop :=
  f.eval (n : ℤ) ≠ 0 ∧ ∃ m : ℕ, Squarefree m ∧ Z < m ∧ (m : ℤ) ^ 2 ∣ f.eval (n : ℤ)

def Candidate (f : ℤ[X]) (Z : ℝ) (b n : ℕ) : Prop :=
  (b : ℤ)^2 ∣ f.eval (n : ℤ) ∧
  ((b : ℝ) ≤ Z → ∃ g : ℕ, Hit f b g n ∧ Z < (b : ℝ) * g)

lemma split_modulus {m : ℕ} (hm : Squarefree m) (D : ℕ) :
    ∃ b g : ℕ, m = b * g ∧ b ∣ D ∧ Squarefree b ∧ b.Coprime g ∧ g.Coprime D := by
  let b := m.gcd D
  obtain ⟨g, hg⟩ := Nat.gcd_dvd_left m D
  have hh : Squarefree (b * g) := hg ▸ hm
  obtain ⟨hc, hb, _⟩ := Nat.squarefree_mul_iff.mp hh
  refine ⟨b, g, hg, Nat.gcd_dvd_right .., hb, hc, ?_⟩
  apply Nat.coprime_of_dvd
  intro p hp hpg hpd
  have hm' : p ∣ m := by rw [hg]; exact dvd_mul_of_dvd_right hpg _
  have hb' : p ∣ b := Nat.dvd_gcd hm' hpd
  exact hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hb' hpg)

lemma Resultant.slope {f : ℤ[X]} {D : ℤ} (h : Resultant f D) {n g : ℕ}
    (hg : g.Coprime D.natAbs) (hd : (g : ℤ) ∣ f.eval (n : ℤ)) :
    IsCoprime (g : ℤ) ((derivative f).eval (n : ℤ)) := by
  have hc : IsCoprime (g : ℤ) D := Int.isCoprime_iff_nat_coprime.mpr (by simpa)
  obtain ⟨a,b,hab⟩ := hc
  obtain ⟨u,v,huv⟩ := h n
  obtain ⟨r,hr⟩ := hd
  refine ⟨a + b * u * r, b * v, ?_⟩
  rw [← huv, hr] at hab
  linear_combination hab

theorem Large.candidate {f : ℤ[X]} {D : ℤ} {Z : ℝ} {n : ℕ}
    (h : Large f Z n) (hd : Resultant f D) :
    ∃ b : ℕ, b ∣ D.natAbs ∧ Squarefree b ∧ Candidate f Z b n := by
  obtain ⟨hne,m,hm,hZ,hv⟩ := h
  obtain ⟨b,g,rfl,hb,hb',hc,hg⟩ := split_modulus hm D.natAbs
  rw [Nat.cast_mul] at hZ hv
  have hh := (dvd_pow_self ((b : ℤ) * g) (show (2 : ℕ) ≠ 0 by decide)).trans hv
  rw [mul_pow] at hv
  refine ⟨b,hb,hb', (dvd_mul_right ..).trans hv, ?_⟩
  intro hbZ
  have hlarge : 1 < g := by
    by_contra! hle
    exact hZ.not_ge ((mul_le_of_le_one_right (Nat.cast_nonneg _)
      (Nat.cast_le_one.mpr hle)).trans hbZ)
  exact ⟨g, ⟨hlarge,hc,hne,(dvd_mul_left ..).trans hv, hd.slope hg ((dvd_mul_left ..).trans hh)⟩, hZ⟩

end SquarefreeBoxes
