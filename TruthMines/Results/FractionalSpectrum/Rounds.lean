module

public import TruthMines.Results.FractionalSpectrum.Pullback
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A round-robin schedule partitions the ordered pairs into cliques.
Use residues modulo 2d−1 and a point at infinity. A pair receives
its sum, with {∞,x} receiving 2x, and an orientation bit. -/

@[expose] public noncomputable section

open scoped Classical Matrix
open Finset Matrix
open TruthMines.Core.LinearAlgebra.PSDProducts TruthMines.Core.Combinatorics.Pentagon TruthMines.Core.Combinatorics.PentagonKernel
namespace TruthMines.Results.FractionalSpectrum

variable {d : ℕ}

def residue (d x : ℕ) := if x < 2*d-1 then x else x-(2*d-1)

def roundNo (i j : Token d) : ℕ :=
  residue d (if i.val = 2*d-1 then 2*j.val else
    if j.val = 2*d-1 then 2*i.val else i.val+j.val)

theorem roundNo_lt {i j : Token d} (h : i ≠ j) : roundNo i j < 2*d-1 := by
  have hn := Fin.val_ne_of_ne h
  unfold roundNo residue
  split_ifs <;> omega

private theorem roundNo_symm (i j : Token d) : roundNo i j = roundNo j i := by
  unfold roundNo
  congr 1
  split_ifs <;> omega

private theorem roundNo_inj {i j k : Token d} (hj : i ≠ j) (hk : i ≠ k)
    (e : roundNo i j = roundNo i k) : j = k := by
  have hj' := Fin.val_ne_of_ne hj
  have hk' := Fin.val_ne_of_ne hk
  unfold roundNo residue at e
  apply Fin.ext
  split_ifs at e <;> omega

abbrev Color (d : ℕ) := Fin 2 × Fin (2*d-1)

def shade (p : Pair d) : Color d :=
  (if p.val.1 < p.val.2 then 0 else 1,⟨_,roundNo_lt p.property⟩)

private theorem shade_inj {p q : Pair d} (h : Meet p q) (e : shade p = shade q) :
    p = q := by
  have r : roundNo p.val.1 p.val.2 = roundNo q.val.1 q.val.2 :=
    congrArg (fun c : Color d => c.2.val) e
  have b := congrArg Prod.fst e
  simp only [shade] at b
  obtain ⟨i,hp,hq⟩ := h
  have rev (e₁ : p.val.1 = q.val.2) (e₂ : p.val.2 = q.val.1) : False := by
    rw [← e₁, ← e₂] at b
    rcases lt_or_gt_of_ne p.property with l|l <;> simp [l, not_lt_of_ge l.le] at b
  rcases hp with rfl|rfl <;> rcases hq with hq|hq <;> rw [← hq] at r
  · have eq := roundNo_inj (j := p.val.2) (hq.symm ▸ p.property) q.property r
    exact Subtype.ext (Prod.ext hq.symm eq)
  · rw [roundNo_symm q.val.1] at r
    have eq := roundNo_inj (j := p.val.2) (hq.symm ▸ p.property) (Ne.symm q.property) r
    exact (rev hq.symm eq).elim
  · rw [roundNo_symm _ q.val.1] at r
    have eq := roundNo_inj (j := p.val.1) (hq.symm ▸ Ne.symm p.property) q.property r
    exact (rev eq hq.symm).elim
  · rw [roundNo_symm p.val.1, roundNo_symm q.val.1] at r
    have eq := roundNo_inj (j := p.val.1) (hq.symm ▸ Ne.symm p.property) (Ne.symm q.property) r
    exact Subtype.ext (Prod.ext eq hq.symm)

def schedule (d : ℕ) : Mat (Pair d) := (width d : ℝ) • (IdK (Color d)).submatrix shade shade

theorem schedule_apply {p q : Pair d} (h : Meet p q) :
    schedule d p q = width d * IdK (Pair d) p q := by
  have he : shade p = shade q ↔ p = q := ⟨shade_inj h, congrArg shade⟩
  simp [schedule,IdK, Matrix.one_apply,he]

theorem schedule_lower (hd : 0 < d) : (schedule d - flat _ 1).PosSemidef := by
  have hc : Fintype.card (Color d) = width d := by simp [Color,width]
  have hw := width_pos hd
  have h : (0 : ℝ) < width d := by exact_mod_cast hw
  have : Nonempty (Color d) := Fintype.card_pos_iff.mp (hc.symm ▸ hw)
  convert ((variance (Color d)).submatrix shade).smul h.le using 1
  ext
  simp only [schedule,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,submatrix_apply,flat_apply,
    hc, mul_sub]
  field_simp

end TruthMines.Results.FractionalSpectrum
