module

public import TruthMines.Results.CMLehmer.Energy

/-!
# Averaging the energy inequality

Each row sees the same fraction of off-circle embeddings. The pair
and local height contributions have means 2h each.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CMLehmer

open RelativeLehmer Core.NumberTheory.TotallyPadic Core.NumberTheory.Arith Polynomial Finset Emb Real
open scoped Classical
open scoped ComplexConjugate

variable {x y : A}

private lemma pair_light (x y : A) : light (pair x y) := by
  have hh (a : A) : light (localHeight a) := light_logsAff Set.finite_range_const
  exact ((hh _).add (hh _)).sub (light_log _)

private lemma pairs_mean (x : A) :
    mean A (fun v ↦ ∑ y ∈ packet x, ∑ z ∈ packet x, pair y z v) =
      #(packet x) * ((#(packet x):ℝ) * (height x + height x)) := by
  simp only [mean_sum,mean_pair]
  have h (y) (hy : y ∈ packet x) :
      ∑ z ∈ packet x, (height y + height z) =
        #(packet x) * (height x + height x) := by
    rw [sum_congr rfl fun z hz ↦ congrArg₂ (· + ·) (packet_stats hy).1
      (packet_stats hz).1,sum_const,nsmul_eq_mul]
  rw [sum_congr rfl h,sum_const,nsmul_eq_mul]

theorem averaged (hx : x ≠ 0) (L : ℝ) :
    let D : ℝ := #(packet x)
    L * offFraction x ≤ 2*D*height x + 4*exp (L+log (D+1))*height x + 1+log (D+1) := by
  let D : ℝ := #(packet x)
  let c := 2*exp (L+log (D+1))
  have hh (a : A) : light (localHeight a) := light_logsAff Set.finite_range_const
  have hs : light (fun v ↦ ∑ y ∈ packet x, L * mark y v) :=
    light_sum fun y _ ↦ (mark_light y).const_mul L
  have ht : light (fun v ↦ (∑ y ∈ packet x, ∑ z ∈ packet x, pair y z v) +
      (∑ y ∈ packet x, c * (localHeight y v + localHeight y⁻¹ v)) +
      v.arch (D*(1+log (D+1)))) :=
    ((light_sum fun _ _ ↦ light_sum fun _ _ ↦ pair_light _ _).add
      (light_sum fun _ _ ↦ ((hh _).add (hh _)).const_mul c)).add (light_arch _)
  have H := mean_mono hs ht (pointwise hx L)
  rw [mean_add,mean_add,pairs_mean,mean_arch] at H
  simp only [mean_sum,mean_const_mul,mean_add,mean_local,height_inv] at H
  rw [sum_congr rfl (fun y (hy : y ∈ packet x) ↦
    congrArg (L * ·) (packet_stats hy).2),sum_const,nsmul_eq_mul] at H
  have ht' (y) (hy : y ∈ packet x) : c * (height y + height y) =
      c * (height x + height x) := by rw [(packet_stats hy).1]
  rw [sum_congr rfl ht',sum_const,nsmul_eq_mul] at H
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (card_pos x) : 0 < (#(packet x):ℝ))
  unfold c D at H
  linarith

end TruthMines.Results.CMLehmer
