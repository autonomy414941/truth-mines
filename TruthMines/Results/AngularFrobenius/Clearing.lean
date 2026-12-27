module

public import TruthMines.Results.AngularFrobenius.Leading

/-! # Simultaneous reduction with the same leading factors -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AngularFrobenius

open Filter Topology Set
open scoped ComplexConjugate

open Finset Module Polynomial

namespace Elim

variable {A : Type} [CommRing A] [Algebra ℂ A]
variable {a b : ℕ} {x u : A} {y : Fin b → A} {q m : ℕ}

def size (f : Fin a → Exponents b) : ℕ :=
  ∑ j, ((f j).base + (f j).target + ∑ i, (f j).inputs i)

def cost (m : ℕ) (f : Fin a → Exponents b) : ℕ :=
  size f + b * (size f * m)

def expression (f : Fin a → Exponents b) (l : Fin a → ℂ)
    (x u : A) (y : Fin b → A) : A :=
  ∑ j, l j • (x^(f j).base * ∏ i, y i ^ (f j).inputs i) * u^(f j).target

def factor (P : Fin b → ℂ[X]) (H : ℕ) (x : A) : A :=
  ∏ i, aeval x (P i) ^ H

theorem cleared {P : Fin b → ℂ[X]} (hP : ∀ i, HasLead x (y i) m q (P i))
    (f : Fin a → Exponents b) (l : Fin a → ℂ) (u : A) :
    Step x u y q (cost m f) (factor P (size f) x * expression f l x u y) := by
  unfold expression
  rw [Finset.mul_sum]
  apply Step.sum
  intro j _
  let e := f j
  let H := size f
  have hH : e.base + e.target + ∑ i, e.inputs i ≤ H :=
    single_le_sum (f := fun j => (f j).base + (f j).target + ∑ i, (f j).inputs i)
      (fun _ _ => Nat.zero_le _) (mem_univ j)
  have hi (i : Fin b) : e.inputs i ≤ H :=
    (single_le_sum (f := e.inputs) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
      (by omega)
  have h1 (i : Fin b) :
      Step x u y q (H*m) (aeval x (P i) ^ H * y i ^ e.inputs i) := by
    obtain ⟨h, hz⟩ := (hP i).steps u
    have h' := (h.pow (H - e.inputs i)).mul (hz.pow (e.inputs i))
    rwa [mul_pow, ← mul_assoc, ← pow_add, ← Nat.add_mul, Nat.sub_add_cancel (hi i)] at h'
  have h2 := Step.prod univ h1
  rw [Finset.prod_mul_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h2
  have hx := (Step.X x u y q).pow e.base
  have hu := (Step.U x u y q).pow e.target
  have hh := ((hx.mul hu).mul h2).smul (l j)
  simp only [Nat.mul_one] at hh
  convert hh.grow (show e.base + e.target + b * (H*m) ≤ cost m f by
    change _ ≤ H + b * (H*m); omega) using 1
  change factor P H x * (l j • (x^e.base * ∏ i, y i ^ e.inputs i) * u^e.target) =
    l j • (x^e.base * u^e.target * (factor P H x * ∏ i, y i ^ e.inputs i))
  simp only [smul_mul_assoc, mul_smul_comm]
  congr 1
  ring

end Elim

end TruthMines.Results.AngularFrobenius
