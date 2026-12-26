module

public import TruthMines.Results.TruncatedRank.Tensor

/-! The simplex lower bound in arbitrary bases. -/

@[expose] public section


open Finset Module TruthMines.Core.Combinatorics.UniformIntegerCoupling

namespace TruthMines.Results.TruncatedRank
noncomputable section

variable {K I : Type} [Field K] [Fintype I] [DecidableEq I] {D : ℕ} {α : I → ℝ} {t : ℝ}

theorem costs_bounded (K : Type) [Field K] (D : ℕ) (hα : ∀ i, 0 ≤ α i) :
    BddBelow (costs K D α) := by
  refine ⟨0,fun c hc => ?_⟩
  obtain ⟨b,w,hw,rfl⟩ := hc
  exact sum_nonneg fun i _ => mul_nonneg (hα i) (sum_nonneg fun j _ => hw.1 i j)

theorem one_leg (K : Type) [Field K] (D : ℕ) (α : I → ℝ) (i : I) :
    α i * (D+1 : ℝ) ∈ costs K D α := by
  let w (a : I) (_ : Ix D) : ℝ := if a = i then 1 else 0
  refine ⟨fun _ => Pi.basisFun K _,w,⟨fun a j => ?_,fun z _ => ?_⟩,?_⟩
  · simp [w]
    split <;> simp
  · simp [w]
  · simp [w,mul_ite,Ix]

private theorem triangular_cost (hα : ∀ i, 0 ≤ α i) {b : LegBases I K D}
    {w : I → Ix D → ℝ} (hc : Cover b w) :
    ∃ f : I → ℕ → ℝ, (∀ i j, 0 ≤ f i j) ∧ Covers D f ∧
      (∑ i, α i * prefixSum (f i) D) ≤ ∑ i, α i * ∑ j, w i j := by
  choose c p hsum hp using fun i => triangular (b i) (w i) (hc.1 i)
  let f (i : I) (j : ℕ) := if h : j < D+1 then c i ⟨j,h⟩ else 0
  refine ⟨f,?_,?_,?_⟩
  · intro i j
    unfold f
    split
    · exact (hp _ _).1
    · exact le_rfl
  · intro a ha
    have hu (i : I) : a i < D+1 :=
      Nat.lt_succ_of_le ((single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq ha)
    let z (i : I) : Ix D := ⟨a i,hu i⟩
    have hz : z ∈ plane I D := (mem_plane z).mpr ha
    have he := leading_nonzero (P := fun i => p i (z i)) hz (fun i => (hp i (z i)).2.1)
    have ht := cover_cost hc he (c := fun i => c i (z i)) (fun i => (hp i (z i)).2.2)
    simpa only [f,hu,dite_true,z] using ht
  · refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hα i)
    simpa only [prefixSum,f,sum_fin_eq_sum_range] using hsum i

theorem lower (K : Type) [Field K] (hm : 2 ≤ Fintype.card I)
    (hα : ∀ i, 0 ≤ α i) (ht : 0 ≤ t) (h : Threshold D α t) :
    t ≤ stableRank K D α := by
  obtain ⟨i,_⟩ := (card_pos.mp (show 0 < (univ : Finset I).card by rw [card_univ]; omega))
  apply le_csInf (show (costs K D α).Nonempty from ⟨_,one_leg K D α i⟩)
  rintro c ⟨b,w,hc,rfl⟩
  obtain ⟨f,hn,hf,hle⟩ := triangular_cost hα hc
  exact (threshold_lower ht hm h hn hf).trans hle

end
end TruthMines.Results.TruncatedRank
