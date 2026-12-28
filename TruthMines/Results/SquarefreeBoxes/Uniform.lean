module

public import TruthMines.Results.SquarefreeBoxes.Cluster

/-!
# Uniform tail bound in a single residue class

The constant, the exceptional polynomial in the base and the minimum
box size are fixed before the modulus, threshold and residue class.
-/

@[expose] public section

open Real Finset MvPolynomial TruthMines.Core.NumberTheory.AdelicPlaceCharges
noncomputable section
namespace SquarefreeBoxes

variable {τ : Type} [Fintype τ]

lemma narrow {s : Finset ℕ} {b : ℕ} {Z : ℝ} (hb : Z < b)
    (hm : ∀ i ∈ s, ∀ j ∈ s, (b : ℤ) ∣ (i : ℤ) - j)
    (hd : ∀ i ∈ s, ∀ j ∈ s, |(i : ℝ) - j| ≤ Z) : #s ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  by_contra hn
  have he : (i : ℤ) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn)
  have he' : (b : ℤ) ≤ |(i : ℤ) - j| := by
    apply Int.le_of_dvd (abs_pos.mpr he)
    rcases le_total 0 ((i : ℤ) - j) with h | h
    · rw [abs_of_nonneg h]; exact hm i hi j hj
    · rw [abs_of_nonpos h]; exact dvd_neg.mpr (hm i hi j hj)
  exact hb.not_ge ((show (b : ℝ) ≤ |(i : ℝ) - j| by exact_mod_cast he').trans (hd i hi j hj))

def ShortClassBound (p : Poly τ) (t : τ → ℕ) (H ε C : ℝ) : Prop :=
  ∀ L : ℝ, L ≤ H → ∀ (b : ℕ) (Z : ℝ), 0 < b → 0 < Z → Z ≤ L →
  ∀ s : Finset ℕ, (∀ i ∈ s, 0 < i ∧ (i : ℝ) ≤ L) →
    (∀ i ∈ s, ∀ j ∈ s, (b : ℤ) ∣ (i : ℤ) - j) →
    ((b : ℝ) ≤ Z → ∀ i ∈ s, ∃ g : ℕ, Detection (fibre p t) b g i ∧ Z < (b : ℝ) * g) →
    Z * #s ≤ C * (L * H ^ ε)

theorem short_class_bound (p : Poly τ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (q : MvPolynomial τ ℚ) (C H₀ : ℝ), q ≠ 0 ∧ 0 < C ∧
      ∀ H, 1 ≤ H → H₀ ≤ H → ∀ t, Inside H t → aeval (point t) q ≠ 0 →
      ShortClassBound p t H ε C := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((Fintype.card (Option τ) + (2 : ℝ)) / ε)
  have hk' : Fintype.card (Option τ) + (2 : ℝ) ≤ (Fintype.card (Fin (k+1)) : ℝ) * ε := by
    rw [Fintype.card_fin]
    exact ((div_lt_iff₀ hε).mp hk).le.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) hε.le)
  obtain ⟨q,d,H₀,hq,h⟩ := cluster_bound p hk'
  refine ⟨q,2 * ((d+1 : ℕ) : ℝ),H₀,hq,by positivity,?_⟩
  intro H hH h₀ t ht hqt L hL b Z hb hZ hZL s hs hm hh
  have hLp := hZ.trans_le hZL
  have hHp := zero_lt_one.trans_le hH
  have hu := one_le_rpow hH hε.le
  have hR : 0 < Z / H ^ ε := by positivity
  have hh' : (#s : ℝ) ≤ (L / (Z / H ^ ε) + 1) * ((d + 1 : ℕ) : ℝ) := by
    apply bin_bound s (fun i => (i : ℝ)) hR hLp.le
      (fun i hi => ⟨Nat.cast_nonneg _, (hs i hi).2⟩)
    intro w hw hd
    by_cases hz : (b : ℝ) ≤ Z
    · exact (h H hH h₀ t ht hqt b Z hb ((hz.trans hZL).trans hL) hZ w
        ⟨fun i hi => ⟨(hs i (hw hi)).1, (hs i (hw hi)).2.trans hL⟩, fun i hi j hj => hm i (hw hi) j (hw hj),
          fun i hi => by
            obtain ⟨g,hg,hz'⟩ := hh hz i (hw hi)
            exact ⟨g,hg,hz'⟩⟩ hd).trans (Nat.le_succ _)
    · apply (narrow (lt_of_not_ge hz) (s := w) (fun i hi j hj => hm i (hw hi) j (hw hj)) ?_).trans
        (Nat.succ_pos d)
      exact fun i hi j hj => (hd i hi j hj).trans (div_le_self hZ.le hu)
  refine (mul_le_mul_of_nonneg_left hh' hZ.le).trans ?_
  rw [← mul_assoc]
  have hn := (rpow_pos_of_pos hHp ε).ne'
  have hz : Z * (L / (Z / H ^ ε) + 1) = L * H ^ ε + Z := by field_simp
  rw [hz]
  have hz' := hZL.trans (le_mul_of_one_le_right hLp.le hu)
  nlinarith [mul_le_mul_of_nonneg_right hz' (Nat.cast_nonneg (α := ℝ) (d+1))]

def ClassBound (p : Poly τ) (t : τ → ℕ) (H ε C : ℝ) : Prop :=
  ∀ (b : ℕ) (Z : ℝ), 0 < b → 0 < Z → Z ≤ H →
  ∀ s : Finset ℕ, (∀ i ∈ s, 0 < i ∧ (i : ℝ) ≤ H) →
    (∀ i ∈ s, ∀ j ∈ s, (b : ℤ) ∣ (i : ℤ) - j) →
    ((b : ℝ) ≤ Z → ∀ i ∈ s, ∃ g : ℕ, Hit (fibre p t) b g i ∧ Z < (b : ℝ) * g) →
    Z * #s ≤ C * H ^ (1 + ε)

theorem class_bound (p : Poly τ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (q : MvPolynomial τ ℚ) (C H₀ : ℝ), q ≠ 0 ∧ 0 < C ∧
      ∀ H, 1 ≤ H → H₀ ≤ H → ∀ t, Inside H t → aeval (point t) q ≠ 0 →
      ClassBound p t H ε C := by
  obtain ⟨q,C,H₀,hq,hC,h⟩ := short_class_bound p hε
  refine ⟨q,C,H₀,hq,hC,?_⟩
  intro H hH h₀ t ht hqt b Z hb hZ hZH s hs hm hh
  rw [Real.rpow_add (zero_lt_one.trans_le hH), Real.rpow_one]
  apply h H hH h₀ t ht hqt H le_rfl b Z hb hZ hZH s hs hm
  intro hz i hi
  obtain ⟨g,hg,hz'⟩ := hh hz i hi
  exact ⟨g,hg.detect,hz'⟩

end SquarefreeBoxes
