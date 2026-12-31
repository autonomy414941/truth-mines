module

public import TruthMines.Results.HyperTrace.Lift
public import TruthMines.Results.MatrixTrace.Projection

/-!
# An admissible separator in every dimension

Start with a single bit. At each higher dimension find the first
unequal pair of slices, separate them, and lift the resulting bounded
statistic over the whole array. Normalize before descending again.
-/

@[expose] public section

namespace TruthMines.Results.HyperTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace MatrixTrace CircularTrace
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests
open scoped ComplexConjugate

variable {p : Parameter} {d n m k : ℕ}
variable {M D R r : ℕ} {S A B L K δ ε : ℝ} {α β z : ℂ}

variable {X Y : Tensor d}

lemma separator (h : Plan p n R M S) (hx : Full n d X) (hy : Full n d Y) (hne : X ≠ Y) :
    ∃ F, Fits n R M S d F ∧ (∀ U, ‖F U‖ ≤ 1) ∧
      exp (-(lossAt R S d M)) ≤ ‖F X-F Y‖ := by
  induction d generalizing M with
  | zero =>
    change Sym at X Y
    let F (U : Sym) := if U = X then (1:ℂ) else 0
    have hu (U : Sym) : ‖F U‖ ≤ 1 := by unfold F; split <;> simp
    refine ⟨F,hu,hu,?_⟩
    change exp (-(M:ℝ)) ≤ ‖F X - F Y‖
    have h' : Y ≠ X := Ne.symm hne
    simp [F,h']
  | succ d ih =>
    change List (Tensor d) at X Y
    change X.length = n ∧ ∀ x ∈ X, Full n d x at hx
    change Y.length = n ∧ ∀ y ∈ Y, Full n d y at hy
    obtain ⟨i,hi,hs⟩ := split_exists hx.1 hy.1 hne
    have hp : Pairing X Y n i := ⟨hx.1,hy.1,hi,hs⟩
    have hu := hi.trans_eq hx.1.symm
    have hv := hi.trans_eq hy.1.symm
    have he : X[i] ≠ Y[i] := by
      intro ht
      apply hs.2
      rw [List.take_succ_eq_append_getElem hu,List.take_succ_eq_append_getElem hv,hs.1,ht]
    obtain ⟨f,hf,hb,hg⟩ := ih (Budget.down h) (hx.2 _ (List.getElem_mem hu))
      (hy.2 _ (List.getElem_mem hv)) he
    obtain ⟨F,hF,hgap⟩ := lift_axis h hp hf hb (by
      simp only [diff,readAt,List.getElem?_eq_getElem hu,List.getElem?_eq_getElem hv,
        Option.getD_some]
      exact hg)
    rw [lossAt]
    exact hF.normalize h hx hy hgap

lemma observed (h : Plan p n R M S) {F : Tensor d → ℂ} (hF : Fits n R M S d F)
    (X Y : Tensor d) (hy : 0 < (slices p n d X).mass Y) :
    ‖score p d F Y‖ ≤ exp (charge R S d M) := by
  obtain ⟨I,hi,rfl⟩ := from_push hy
  rw [score_at]
  exact joint_bound h ((grades n R d).widen (hF X) h.aperture h.positive)
    (masks_short (whole_short n d) hi)

lemma test (h : Horizon p n R S) (hx : Full n d X) (hy : Full n d Y) (hne : X ≠ Y) :
    ∃ T : Tensor d → ℝ, bounded T ∧
      2*exp (-(3*S^degree d)) ≤ (slices p n d X).E T - (slices p n d Y).E T := by
  obtain ⟨F,hF,_,hg⟩ := separator (outer h) hx hy hne
  obtain ⟨T,ht,he⟩ := project (observed (outer h) hF X) (observed (outer h) hF Y)
    (by rw [unbiased_slices p F hx,unbiased_slices p F hy]; exact (exp_pos _).trans_le hg)
  refine ⟨T,ht,?_⟩
  rw [he,unbiased_slices p F hx,unbiased_slices p F hy]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hg (exp_pos _).le)
  rw [← exp_add]
  have hl := Budget.bound (outer h) d
  rw [Nat.cast_one,one_pow,one_mul] at hl
  exact times_exp (by linarith [(Budget.lower (outer h) d).2,one_le_pow₀ h.one (n := degree d)])

end

end TruthMines.Results.HyperTrace
