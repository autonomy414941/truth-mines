module

public import TruthMines.Results.RelativeLehmer.Energy
public import TruthMines.Core.NumberTheory.MahlerMeasure.LogarithmicKernel

/-!
# Archimedean energy of the union of the layers

Radially contract by exp(-1/N) after folding into the unit disk.
The positive logarithmic kernel controls all pairs at once. Only the
N diagonal terms pay a logarithmic cost.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.RelativeLehmer

open Core.NumberTheory.Arith Emb Core.NumberTheory.TotallyPadic Core.NumberTheory.MahlerMeasure.LogKernel Real Finset
open scoped Classical

variable {ι : Type*}

lemma arch_pair (σ : A →+* ℂ) {D : ℝ} (hd : 0 < D)
    {s : Finset ι} {f : ι → A} (hf : Set.InjOn f s)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) :
    kernel (point (1/D) (σ (f i))) (point (1/D) (σ (f j))) ≤
      pair (f i) (f j) ⟨none,σ⟩ + 1/D + if i = j then log (D+1) else 0 := by
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl]
    exact (kernel_self hd _).trans
      (le_add_of_nonneg_left (add_nonneg (pair_diag ..) (by positivity)))
  rw [ite_eq_right h,add_zero,pair,local_eq,local_eq]
  have hne := σ.injective.ne (show f i ≠ f j from fun he ↦ h (hf hi hj he))
  have he := kernel_chord (show 0 ≤ 1/D by positivity) (show 0 ≤ 1/D by positivity) hne
  change _ ≤ cost (σ (f i)) + cost (σ (f j)) - log ‖σ (f i - f j)‖ + 1/D
  rw [map_sub]
  linarith

lemma joint_bound (σ : A →+* ℂ) {s : Finset ι} (hs : 0 < #s)
    (f : ι → A) (hf : Set.InjOn f s) :
    -(#s:ℝ) * (1 + log (#s + 1 : ℝ)) ≤
      ∑ i ∈ s, ∑ j ∈ s, pair (f i) (f j) ⟨none,σ⟩ := by
  have hd : 0 < (#s:ℝ) := Nat.cast_pos.mpr hs
  have H := sum_le_sum (s := s) fun _ hi ↦
    sum_le_sum (s := s) fun _ hj ↦ arch_pair σ hd hf hi hj
  have hz := le_trans (energy_nonneg (s := s) (f := fun i ↦ point (1/(#s:ℝ)) (σ (f i)))
    (fun _ _ ↦ point_inside (by positivity) _)) H
  simp only [sum_add_distrib, sum_const,nsmul_eq_mul, sum_ite_eq] at hz
  rw [sum_congr rfl (fun i (hi : i ∈ s) ↦
    ite_eq_left (t := log (#s+1:ℝ)) (e := (0:ℝ)) hi),sum_const,
    nsmul_eq_mul,mul_one_div,div_self hd.ne'] at hz
  linarith

theorem arch_total {p : Nat.Primes} {x : A} (hx : Nontorsion x) (hs : Separated p x)
    (σ : A →+* ℂ) {m : ℕ} (hm : 0 < m) :
    -((relativeDegree p x:ℝ)*m) * (1 + log (relativeDegree p x * (m:ℝ)+1)) ≤
      total p x m ⟨none,σ⟩ := by
  let s := range m ×ˢ conjugates p x
  let f (z : ℕ × A) := z.2^(p.val^z.1)
  have hc : #s = relativeDegree p x * m := by
    rw [card_product,card_range,card_conjugates,mul_comm]
  have hf : Set.InjOn f s := by
    rintro ⟨i,y⟩ hi ⟨j,z⟩ hj he
    have hy : y ∈ conjugates p x := (mem_product.mp hi).2
    have hz : z ∈ conjugates p x := (mem_product.mp hj).2
    have hij : i = j := by_contra fun h ↦ layers_ne hx hy hz h he
    subst j
    exact Prod.ext rfl (hs i hy hz he)
  have H := joint_bound σ (show 0 < #s by rw [hc]; exact Nat.mul_pos (relativeDegree_pos p x) hm) f hf
  rw [hc,Nat.cast_mul] at H
  refine H.trans_eq ?_
  unfold s
  simp only [sum_product,f,total,block]
  exact sum_congr rfl fun _ _ ↦ sum_comm

end TruthMines.Results.RelativeLehmer
