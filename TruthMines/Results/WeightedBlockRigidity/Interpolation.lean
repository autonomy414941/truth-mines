module

public import TruthMines.Results.WeightedBlockRigidity.Statement
import TruthMines.Results.WeightedBlockRigidity.Pairing

/-! Finite interpolation by weighted Gram products. -/

public section

namespace TruthMines.Results.WeightedBlockRigidity

open Finset

variable {K ι β : Type*} [Field K] [StarRing K]

variable {c : ι → K} {L : Submodule K (ι → K)} {p : ι → β}

omit [StarRing K] in
theorem keep_row (ht : Separates L p) (i : ι) (z : L) (s : Finset ι) :
    ∃ w : L, (∀ j, p j = p i → w.val j = z.val j) ∧
      ∀ j ∈ s, p j ≠ p i → w.val j = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨z, fun _ _ => rfl, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨w, hw, hw'⟩ := ih
    by_cases e : p i = p a
    · refine ⟨w, hw, ?_⟩
      intro j hj hj'
      rcases mem_insert.mp hj with rfl | h
      · exact (hj' e.symm).elim
      · exact hw' j h hj'
    obtain ⟨f, hb, hf', hxy⟩ := ht i a e
    let d := f i - f a
    have hd : d ≠ 0 := sub_ne_zero.mpr hxy
    let v : L := ⟨d⁻¹ • ((fun k => f k * w.val k) - f a • w.val),
      L.smul_mem _ (L.sub_mem (hf' w) (L.smul_mem _ w.property))⟩
    have eval (k : ι) : v.val k = d⁻¹ * ((f k - f a) * w.val k) := by
      rw [sub_mul]
      rfl
    refine ⟨v, ?_, ?_⟩
    · intro j hj
      have hf : f j = f i := hb j i hj
      rw [eval, hf, ← mul_assoc, inv_mul_cancel₀ hd, one_mul, hw j hj]
    · intro j hj hj'
      rw [eval]
      rcases mem_insert.mp hj with rfl | h
      · simp
      · simp [hw' j h hj']

omit [StarRing K] in
theorem project_row [Fintype ι] (ht : Separates L p) (i : ι) (z : L) :
    ∃ w : L, (∀ j, p j = p i → w.val j = z.val j) ∧
      ∀ j, p j ≠ p i → w.val j = 0 := by
  obtain ⟨w, h, g⟩ := keep_row ht i z univ
  exact ⟨w, h, fun j => g j (mem_univ j)⟩

omit [StarRing K] in
theorem stable_of_separates [Fintype ι] (ht : Separates L p) : Stable L p := by
  classical
  intro u hu z
  let a : ι → Set.range p := Set.rangeFactorization p
  have ha : Function.Surjective a := Set.rangeFactorization_surjective
  let r := Function.surjInv ha
  have hr (b) : a (r b) = b := Function.surjInv_eq ha b
  choose w hw hw' using fun b => project_row ht (r b) z
  have h (i : ι) (b) : p i = p (r b) ↔ a i = b := by
    change (a i).val = (a (r b)).val ↔ _
    rw [hr, Subtype.val_inj]
  suffices (fun i => u i * z.val i) = ∑ b, u (r b) • (w b).val by
    rw [this]
    exact L.sum_mem fun b _ => L.smul_mem _ (w b).property
  funext i
  rw [Finset.sum_apply, sum_eq_single (a i)]
  · have e := (h i (a i)).mpr rfl
    simp only [Pi.smul_apply, smul_eq_mul, hw _ i e, hu i _ e]
  · intro b _ hb
    simp [hw' b i (mt (h i b).mp (Ne.symm hb))]
  · simp

theorem stable_rows [Fintype ι] (ht : Triple c L) : Stable L (row c L) := by
  apply stable_of_separates
  intro i j e
  have sep : ∃ x y : L, gram c x.val y.val i ≠ gram c x.val y.val j := by
    by_contra! h
    exact e (funext fun x => funext fun y => h x y)
  obtain ⟨x, y, hxy⟩ := sep
  exact ⟨_, fun _ _ h => gram_eq h x y, ht x y, hxy⟩

theorem full_on (hc : ∀ i, c i ≠ 0) (ha : Active L) (he : Compatible c L p)
    (hs : Stable L p) (s : Finset ι) : ∃ w : L, ∀ i ∈ s, w.val i ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨w, hw⟩ := ih
    by_cases h : w.val a = 0
    · obtain ⟨x, hx⟩ := ha a
      let u : ι → K := fun i => if p i = p a then 1 else 0
      have hu : Blockwise p u := fun i j hij => by simp [u, hij]
      let v : L := ⟨w.val + fun k => u k * x.val k, L.add_mem w.property (hs u hu x)⟩
      refine ⟨v, ?_⟩
      intro i hi
      change w.val i + u i * x.val i ≠ 0
      rcases mem_insert.mp hi with rfl | h'
      · simp [h, u, hx]
      · have hn : p i ≠ p a := fun e =>
          active_at (hc i) (he i a e) w (hw i h') h
        simpa [u, hn] using hw i h'
    · exact ⟨w, fun i hi => (mem_insert.mp hi).elim (fun e => e.symm ▸ h) (hw i)⟩

end TruthMines.Results.WeightedBlockRigidity
