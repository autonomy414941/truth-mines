module

public import TruthMines.Results.AbcDensity.Exclusions

/-!
# A block of possible divisibility prescriptions

Each selection under the logarithmic cap produces a permissible
modulus. Its cost is proportional to the radical of the selection.
-/

@[expose] public section

open Filter Real Finset TruthMines.Core.NumberTheory.AbcCounting TruthMines.Core.NumberTheory

noncomputable section

namespace TruthMines.Results.AbcDensity

variable {P Q : Finset ℕ} {a D X H W Y : ℝ} {w q d n : ℕ}

def Strong (a : ℝ) (x : ℤ) := (ABC.radical x.natAbs:ℝ) < (x.natAbs:ℝ)^a

def Eligible (a b c X : ℝ) (u : Signed) : Prop :=
  Primitive u ∧ (peak u:ℝ) ≤ X ∧ Strong a u.1 ∧ Strong b u.2.1 ∧ Strong c u.2.2

lemma Prescription.strong (hd : Prescription P q w (X^(1-a)) d) (ha : a ≤ 1) {x : ℤ}
    (hx : x ≠ 0) (hh : (x.natAbs:ℝ) ≤ X) {t : Finset Pair} (hf : fits d t x.natAbs) :
    Strong a x := by
  have hx₀ := Int.natAbs_pos.mpr hx
  have hx' : (0:ℝ) < x.natAbs := Nat.cast_pos.mpr hx₀
  have hh' : d ∣ 1 * x.natAbs := by rw [one_mul]; exact ⟨_,hf.choose_spec.1⟩
  have hi := radical_after_division (by decide : 0 < 1) hx₀ hh' (le_refl _)
  rw [Nat.gcd_one_left,mul_one] at hi
  have hd' : (ABC.radical d:ℝ) * (x.natAbs:ℝ)^(1-a) < d :=
    lt_of_le_of_lt (by gcongr) hd.lower
  apply lt_of_mul_lt_mul_right _ (show (0:ℝ) ≤ d by positivity)
  calc
    (ABC.radical x.natAbs:ℝ) * d ≤ (ABC.radical d:ℝ) * x.natAbs := by exact_mod_cast hi
    _ = (x.natAbs:ℝ)^a * ((ABC.radical d:ℝ) * (x.natAbs:ℝ)^(1-a)) := by
      rw [mul_left_comm,← rpow_add hx',add_sub_cancel, rpow_one]
    _ < _ := mul_lt_mul_of_pos_left hd' (by positivity)

lemma support_radical (hp : ∀ p ∈ P, log p ≤ H)
    (hs : supported P w) : (ABC.radical w:ℝ) ≤ exp (#w.primeFactors * H) := by
  rw [ABC.radical,Nat.cast_prod,Real.exp_nat_mul]
  rw [← Finset.prod_const]
  refine prod_le_prod₀ (by intros; positivity) ?_
  intro p h
  exact (log_le_iff_le_exp (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors h).pos)).mp
    (hp p (hs.2 h))

structure Width (a X W H : ℝ) (n : ℕ) (Y : ℝ) : Prop where
  height : n * H + Y ≤ (1-a) * log X
  rad : exp (n * H) ≤ W

lemma Width.selection (h : Width a X W H n Y) (hx : 0 < X)
    (hp : ∀ p ∈ P, log p ≤ H) (hu : Q ⊆ P) (hw : w ∈ block Q n (n*H+Y)) :
    supported P w ∧ (w:ℝ) ≤ X^(1-a) ∧ (ABC.radical w:ℝ) ≤ W := by
  obtain ⟨hs,hc,hl⟩ := mem_block.mp hw
  have hs' : supported P w := ⟨hs.1,hs.2.trans hu⟩
  refine ⟨hs',?_,(support_radical hp hs').trans (by rw [hc]; exact h.rad)⟩
  rw [← log_le_log_iff (Nat.cast_pos.mpr hs.1) (by positivity),log_rpow hx]
  exact hl.trans h.height

end TruthMines.Results.AbcDensity
