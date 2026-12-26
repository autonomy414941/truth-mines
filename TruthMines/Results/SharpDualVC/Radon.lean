module

public import TruthMines.Results.SharpDualVC.Parameters
public import TruthMines.Results.SharpDualVC.Weights
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# A Radon partition from a linear dependence

Decode a nonzero nonnegative vector by thresholding at successive scales.
A positive combination of encoded rows decodes to a point of their coordinate
convex hull. Consequently any linear dependence among the vectors gives a
Radon partition, by separating its positive and negative coefficients.
-/

@[expose] public section

namespace TruthMines.Results.SharpDualVC

open Finset

variable {n m : ℕ}

private def readChain (z : Fin m → ℚ) (i : Fin n) : Finset (Fin m) :=
  univ.filter fun p => mass z ≤ scale m i * z p

private theorem readChain_mono {z : Fin m → ℚ} (hz : ∀ p, 0 ≤ z p) :
    Monotone (readChain (n := n) z) := by
  intro i j hij p hp
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2.trans
    (mul_le_mul_of_nonneg_right (scale_mono m hij) (hz p))⟩

private theorem readChain_meets {z : Fin m → ℚ} (hz : 0 < mass z)
    (i : Fin n) (B : Finset (Fin m))
    (h : (m : ℚ) * mass z < scale m i * ∑ p ∈ B, z p) :
    ∃ p ∈ B, p ∈ readChain z i := by
  by_contra! hno
  have hc : B.card ≤ m := by simpa using card_le_univ B
  apply h.not_ge
  rw [mul_sum]
  calc
    _ ≤ ∑ _p ∈ B, mass z := sum_le_sum fun p hp =>
      le_of_not_ge fun hge => hno p hp (mem_filter.mpr ⟨mem_univ p, hge⟩)
    _ = (B.card : ℚ) * mass z := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hz.le

private theorem readChain_nonempty {z : Fin m → ℚ} (hz : 0 < mass z)
    (i : Fin n) : (readChain z i).Nonempty := by
  obtain ⟨p, _, hp⟩ := readChain_meets hz i univ (mul_lt_mul_of_pos_right (lt_scale m i) hz)
  exact ⟨p, hp⟩

section
variable {ι : Type} (P : Finset ι) (w : ι → ℚ) (v : ι → Fin m → ℚ)

private theorem sum_entries (B : Finset (Fin m)) :
    ∑ p ∈ B, (∑ r ∈ P, w r • v r) p = ∑ r ∈ P, w r * ∑ p ∈ B, v r p := by
  simp only [sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
  rw [sum_comm]

private theorem mass_sum : mass (∑ r ∈ P, w r • v r) = ∑ r ∈ P, w r * mass (v r) :=
  sum_entries P w v univ

private theorem weighted_lt {f g : ι → ℚ} (hw : ∀ r ∈ P, 0 ≤ w r)
    (hp : ∃ r ∈ P, 0 < w r) (h : ∀ r ∈ P, f r < g r) :
    (∑ r ∈ P, w r * f r) < ∑ r ∈ P, w r * g r := by
  obtain ⟨r, hr, hpos⟩ := hp
  exact sum_lt_sum (fun j hj => mul_le_mul_of_nonneg_left (h j hj).le (hw j hj))
    ⟨r, hr, mul_lt_mul_of_pos_left (h r hr) hpos⟩

end

variable {A : Fin n → Finset (Fin m)} {O : Finset (Fin n)}

private theorem decode_inHull (P : Finset (Finset (Fin n)))
    (v : Finset (Fin n) → Fin m → ℚ) (hv : ∀ r ∈ P, Encodes A O r (v r))
    (w : Finset (Fin n) → ℚ) (hw : ∀ r ∈ P, 0 ≤ w r) (hp : ∃ r ∈ P, 0 < w r) :
    InHull (chainClass A O) P (write A O (readChain (∑ r ∈ P, w r • v r))) := by
  let z := ∑ r ∈ P, w r • v r
  have hz : 0 < mass z := by
    unfold z
    rw [mass_sum]
    obtain ⟨r, hr, hpos⟩ := hp
    exact sum_pos' (fun j hj => mul_nonneg (hw j hj) (hv j hj).2.1.le)
      ⟨r, hr, mul_pos hpos (hv r hr).2.1⟩
  have hz' (p : Fin m) : 0 ≤ z p := by
    simp only [z, sum_apply, Pi.smul_apply, smul_eq_mul]
    exact sum_nonneg fun r hr => mul_nonneg (hw r hr) ((hv r hr).1 p)
  have hyes (i : Fin n) (h : ∀ r ∈ P, test O r i) : readChain z i ⊆ A i := by
    intro p hp'
    by_contra hn
    apply (mem_filter.mp hp').2.not_gt
    simp only [z, sum_apply, Pi.smul_apply, smul_eq_mul, mass_sum, mul_sum]
    simp_rw [mul_left_comm (scale m i)]
    exact weighted_lt P w hw hp (fun r hr => (hv r hr).2.2 i |>.1 (h r hr) p hn)
  have hno (i : Fin n) (h : ∀ r ∈ P, ¬test O r i) : ¬readChain z i ⊆ A i := by
    have ht : (m : ℚ) * mass z < scale m i * ∑ p ∈ (A i)ᶜ, z p := by
      unfold z
      rw [mass_sum, sum_entries, mul_sum, mul_sum]
      simp_rw [mul_left_comm (m : ℚ), mul_left_comm (scale m i)]
      exact weighted_lt P w hw hp (fun r hr => (hv r hr).2.2 i |>.2 (h r hr))
    obtain ⟨p, hp', hin⟩ := readChain_meets hz i (A i)ᶜ ht
    exact fun hsub => mem_compl.mp hp' (hsub hin)
  refine ⟨write_mem A O _ (readChain_mono hz') (readChain_nonempty hz),
    hp.imp (fun _ hx => hx.1), fun i => ?_⟩
  change ((∀ r ∈ P, i ∈ r) → i ∈ write A O (readChain z)) ∧
    ((∀ r ∈ P, i ∉ r) → i ∉ write A O (readChain z))
  by_cases ho : i ∈ O
  · simpa [write, test, ho] using And.intro (hyes i) (hno i)
  · simpa [write, test, ho] using And.intro (hno i) (hyes i)

/-- Any Radon-independent set in this class has at most as many rows as
there are points in the ground set for its chains. -/
theorem chainClass_radon_le (hn : 0 < n) (A : Fin n → Finset (Fin m))
    (O : Finset (Fin n)) : radonNumber (chainClass A O) ≤ m := by
  classical
  apply radon_le
  intro S hs
  have enc (r : Finset (Fin n)) : ∃ v, r ∈ S → Encodes A O r v := by
    by_cases hr : r ∈ S
    · obtain ⟨v, hv⟩ := exists_encoding hn (hs.1 hr)
      exact ⟨v, fun _ => hv⟩
    · exact ⟨0, fun h => (hr h).elim⟩
  choose v hv using enc
  suffices hi : LinearIndepOn ℚ v S by
    have hc := (show LinearIndependent ℚ (fun r : S => v r.val) from hi).fintype_card_le_finrank
    simpa using hc
  by_contra hdep
  obtain ⟨w, hw, r, hr, hw'⟩ := not_linearIndepOn_finset_iff.mp hdep
  have hzero : (∑ i ∈ S, w i * mass (v i)) = 0 := by
    rw [← mass_sum, hw]
    simp [mass]
  have hne : ∃ i ∈ S, w i * mass (v i) ≠ 0 :=
    ⟨r, hr, mul_ne_zero hw' (hv r hr).2.1.ne'⟩
  obtain ⟨a, ha, hap⟩ := exists_pos_of_sum_zero_of_exists_nonzero _ hzero hne
  obtain ⟨b, hb, hbn⟩ := exists_neg_of_sum_zero_of_exists_nonzero _ hzero hne
  have hwa : 0 < w a := pos_of_mul_pos_left hap (hv a ha).2.1.le
  have hwb : w b < 0 := neg_of_mul_neg_left hbn (hv b hb).2.1.le
  let P := S.filter fun r => 0 ≤ w r
  have hP : P ⊆ S := filter_subset _ _
  have haP : a ∈ P := mem_filter.mpr ⟨ha, hwa.le⟩
  have hbP : b ∈ S \ P := mem_sdiff.mpr ⟨hb, fun hh => hwb.not_ge (mem_filter.mp hh).2⟩
  have hweights (i) (hi : i ∈ S \ P) : 0 ≤ -w i := by
    obtain ⟨his, hip⟩ := mem_sdiff.mp hi
    exact neg_nonneg.mpr (le_of_not_ge fun he => hip (mem_filter.mpr ⟨his, he⟩))
  have he : (∑ i ∈ P, w i • v i) = ∑ i ∈ S \ P, -w i • v i := by
    simp only [neg_smul, sum_neg_distrib]
    exact eq_neg_of_add_eq_zero_right ((sum_sdiff hP).trans hw)
  apply hs.2 P hP ⟨a, haP⟩ ⟨b, hbP⟩
  refine ⟨_, decode_inHull P v (fun i hi => hv i (hP hi)) w
    (fun i hi => (mem_filter.mp hi).2) ⟨a, haP, hwa⟩, ?_⟩
  rw [he]
  exact decode_inHull (S \ P) v (fun i hi => hv i (mem_sdiff.mp hi).1)
    (fun i => -w i) hweights ⟨b, hbP, neg_pos.mpr hwb⟩

end TruthMines.Results.SharpDualVC
