module

public import TruthMines.Results.AverageTrace.Pivot

/-!
# Getting the initial signal from the first bit discrepancy
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real
open scoped ComplexConjugate

variable {x y w : Bits} {p : Parameter} {i j k l m n N R r s d : ℕ}
variable {a b c t u δ E B L : ℝ} {z v q : ℂ}
variable {f g h : Bits → ℂ} {α β γ : ℂ}
variable {P Q : Mark}

def letterMark : Mark := fun b _ => if b = 0 then 0 else 1

lemma letter_live (a δ : ℝ) (r : ℕ) : Live a δ r letterMark := by
  intro b
  unfold letterMark
  apply State.scalar
  split <;> simp

lemma letter_gap (h : Pairing x y N d) : ‖diff letterMark x y d‖ = 1 := by
  have hd := h.proper
  have hx : d < x.length := by rw [h.left]; exact hd
  have hy : d < y.length := by rw [h.right]; exact hd
  have hn : x[d] ≠ y[d] := by
    intro he
    apply h.split.2
    rw [List.take_succ_eq_append_getElem hx,List.take_succ_eq_append_getElem hy,h.split.1,he]
  simp only [diff,readAt,letterMark,List.getElem?_eq_getElem hx,List.getElem?_eq_getElem hy,
    Option.getD_some]
  generalize x[d] = b at hn ⊢
  generalize y[d] = c at hn ⊢
  fin_cases b <;> fin_cases c <;> simp_all

lemma seed_pivot {ι : Type} [Inhabited ι] [Marks ι] {x y : List ι} {P : MarkOn ι}
    (h : Pairing x y N d) (ha : 0 < a) (ha' : a ≤ 1) (hL : 1 ≤ L)
    (hN : 2*N ≤ exp L) (hE : 400*L/a ≤ E) (hp : Live a δ r P)
    (hu : ∀ i, ‖diff P x y i‖ ≤ 2) (hg : exp (-L) ≤ ‖diff P x y d‖) :
    Pivot x y N d a δ r E := by
  obtain ⟨Q,hQ⟩ := series_polynomial N d (diff P x y) (exp (-a))
  have hs : ∀ z, ‖z‖ = 1 → ‖Q.eval z‖ ≤ exp L := by
    intro z hz
    rw [hQ]
    have hv : ‖(exp (-a):ℂ)*z‖ ≤ 1 := by rw [norm_damped z hz,exp_le_one_iff]; linarith
    exact le_trans (series_le (by norm_num : (0:ℝ) ≤ 2) (fun i _ _ => hu i) hv) (by linarith)
  have hh : exp (-L) ≤ ‖Q.eval 0‖ := by rwa [hQ,mul_zero,series_zero h.proper]
  obtain ⟨z,hz,hf,hg⟩ := arc_base ha ha' hL Q hs hh
  rw [hQ] at hg
  exact ⟨P,z,hp,hz,by linarith,(exp_le_exp.mpr (neg_le_neg hE)).trans hg⟩

lemma initial_pivot (h : Pairing x y N d) (ha : 0 < a) (ha' : a ≤ 1) (hL : 1 ≤ L)
    (hN : 2*N ≤ exp L) (hE : 400*L/a ≤ E) (δ : ℝ) (r : ℕ) :
    Pivot x y N d a δ r E := by
  refine seed_pivot h ha ha' hL hN hE (letter_live _ _ _) ?_ ?_
  · intro i
    rw [diff]
    refine (norm_sub_le _ _).trans ?_
    simp only [readAt,letterMark]
    split <;> split <;> norm_num
  rw [letter_gap h,exp_le_one_iff]
  linarith

end

end TruthMines.Results.AverageTrace
