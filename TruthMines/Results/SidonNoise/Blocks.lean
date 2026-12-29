module

public import TruthMines.Results.SidonNoise.Codes

/-!
# Using different additive experiments on two parts of the word
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SidonNoise

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory
open TruthMines.Core.InformationTheory.Law (iid iid_pos iid_entropy iid_variance variance)

variable {q L M n m : ℕ} {Z W : Type}

def combined (s : Shifts q L Z) (t : Shifts q M W)
    (C : Finset (Word q (n+m))) (z : (Fin n → Z) × (Fin m → W)) (a : C) :
    Word L n × Word M m :=
  (output s z.1 (a.val ∘ Fin.castAdd m), output t z.2 (a.val ∘ Fin.natAdd n))

theorem combined_sparse (s : Shifts q L Z) (t : Shifts q M W)
    {C : Finset (Word q (n+m))} (hc : Sidon C) : Sparse (combined s t C) := by
  apply hc.sparse _ (fun z ↦ Fin.append (s.step ∘ z.1) (t.step ∘ z.2))
  · intro z w h
    apply Prod.ext
    · funext i
      apply s.inj
      simpa only [Fin.append_left, comp_apply] using congrFun h (Fin.castAdd m i)
    · funext i
      apply t.inj
      simpa only [Fin.append_right, comp_apply] using congrFun h (Fin.natAdd n i)
  · intro z w a b he i
    cases i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left, comp_apply]
      exact congrArg Fin.val (congrFun (congrArg Prod.fst he) i)
    | right i =>
      simp only [Fin.append_right, comp_apply]
      exact congrArg Fin.val (congrFun (congrArg Prod.snd he) i)

variable [Fintype Z] [Fintype W] {s : Shifts q L Z} {t : Shifts q M W}
  {p : Law Z} {r : Law W} {u v : ℕ → ℝ} {U V : ℝ}

theorem combined_info (hu : Budget s p u U) (hv : Budget t r v V)
    (C : Finset (Word q (n+m))) [Nonempty C] :
    (sample C (joined (iid p n) (iid r m))).info (uncurry (combined s t C)) ≤
      n * log U + m * log V := by
  let g (y : Word L n × Word M m) := density L n u U y.1 * density M m v V y.2
  have hg (y) : 0 < g y := mul_pos (hu.density_pos _) (hv.density_pos _)
  have ht : ∑ y, g y ≤ 1 := by
    simp only [g, Fintype.sum_prod_type, ← mul_sum, ← sum_mul]
    exact (mul_le_mul (hu.density_sum n) (hv.density_sum m)
      (sum_nonneg fun _ _ ↦ (hv.density_pos _).le) one_pos.le).trans_eq (one_mul _)
  refine ((sample C (joined (iid p n) (iid r m))).code (uncurry (combined s t C)) g
    (fun _ ↦ (hg _).le) ht (fun _ _ ↦ hg _)).trans ?_
  rw [sample_swap]
  apply Law.mean_le
  intro a _
  let f (z : Fin n → Z) := -log (density L n u U (output s z (a.val ∘ Fin.castAdd m)))
  let h (z : Fin m → W) := -log (density M m v V (output t z (a.val ∘ Fin.natAdd n)))
  have he (z : (Fin n → Z) × (Fin m → W)) :
      -log (g (uncurry (combined s t C) (z,a))) = f z.1 + h z.2 := by
    simp only [g, combined, f, h, uncurry, log_mul (hu.density_pos _).ne'
      (hv.density_pos _).ne', neg_add]
  simp only [he]
  rw [joined_add]
  exact add_le_add (hu.word_score _) (hv.word_score _)

theorem block_bound (hu : Budget s p u U) (hv : Budget t r v V)
    (hp : ∀ i, 0 < p.w i) (hr : ∀ i, 0 < r.w i)
    {C : Finset (Word q (n+m))} (hc : Sidon C) (h : C.Nonempty) :
    min (2 * log C.card) (log C.card + (n*p.entropy + m*r.entropy)) ≤
      n * log U + m * log V + log 2 + √(n * variance p + m * variance r) := by
  let _ : Nonempty C := Finset.nonempty_coe_sort.mpr h
  have he := (combined_sparse s t hc).lower (joined (iid p n) (iid r m))
  rw [Fintype.card_coe, joined_entropy (iid_pos hp) (iid_pos hr), iid_entropy hp, iid_entropy hr,
    joined_var (iid_pos hp) (iid_pos hr), iid_variance hp, iid_variance hr] at he
  exact he.trans (by linarith [combined_info hu hv C])

end TruthMines.Results.SidonNoise
