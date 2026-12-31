module

public import TruthMines.Results.HyperTrace.Normalization
public import TruthMines.Results.MatrixTrace.Seed
public import TruthMines.Results.MatrixTrace.Total

/-!
# Separating the sequence of slices with a mark on one slice

The distinction furnished by the inner axes is a bounded mark on a
single slice. The amplification on the outer axis retains the graded
condition on the inner masks with degree at most the new rank.
-/

@[expose] public section

namespace TruthMines.Results.HyperTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace MatrixTrace CircularTrace
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests
open scoped ComplexConjugate

variable {p : Parameter} {d n m k : ℕ}
variable {M D R r : ℕ} {S A B L K δ ε : ℝ} {α β z : ℂ}

lemma relabel_layer {ι κ τ : Type} {Γ : Grades κ} {U : Surface ι κ}
    (h : Layer Γ δ ε D r U) (g : τ → ι) :
    Layer Γ δ ε D r (fun x => U (x.map g)) := by
  induction h with
  | coeff hc => exact .coeff hc
  | mix _ _ h ihA ihB => exact ihA.mix ihB h
  | step hz h0 _ ih =>
    refine .step hz h0 fun b => ?_
    simpa only [List.map_append,List.map_singleton] using ih (g b)

lemma lift_axis (h : Plan p n R M S) {X Y : List (Tensor d)} {i : ℕ}
    (hp : Pairing X Y n i) {f : Tensor d → ℂ}
    (hf : Fits n R (R*M) S d f) (hb : ∀ U, ‖f U‖ ≤ 1)
    (hg : exp (-(lossAt R S d (R*M))) ≤ ‖diff (fun x _ => f x) X Y i‖) :
    ∃ F, Fits n R M S (d+1) F ∧ exp (-(M*lossAt R S d (R*M)*S^131)) ≤ ‖F X-F Y‖ := by
  let P : MarkOn (Tensor d) := fun x _ => f x
  let Γ := grades n R d
  let ρ (I : Mini n d) := restrict d (expand n d I)
  let ε := angular S/(↑(R*M:ℕ):ℝ)
  let _ := gridMarks Γ ρ 1 (Budget.down h).aperture
  have ht (a δ : ℝ) : Live a δ 1 P := by
    change Balanced Γ ρ 1 ε a δ 1 P
    exact ⟨fun x => .scalar (hb x),fun x => Layer.coeff (hf x)⟩
  have hu (j : ℕ) : ‖diff P X Y j‖ ≤ 2 :=
    (norm_sub_le _ _).trans ((add_le_add (hb _) (hb _)).trans (by norm_num))
  have hk := Budget.one (Budget.down h) d
  have h₀ := MatrixTrace.start h hp hk ht hu hg
  obtain ⟨r,Q,z,hr,hQ,hz,hgap⟩ := h.amplify le_rfl hp
    (le_mul_of_one_le_right h.count_pos.le hk) h₀
  have hQ' : Balanced Γ ρ 1 ε 0 (angular S/M) r Q := hQ
  have hA := hQ'.total (Budget.down h).aperture h.aperture hz hr
  unfold ε at hA
  rw [Nat.one_mul,← Budget.further h] at hA
  refine ⟨totalMark z Q,fun U => ?_,hgap⟩
  rw [grades,stack]
  simp only [Nat.mul_one]
  exact ⟨_,relabel_layer hA (entry (U : List (Tensor d))),rfl⟩

end

end TruthMines.Results.HyperTrace
