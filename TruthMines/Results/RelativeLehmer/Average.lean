module

public import TruthMines.Results.RelativeLehmer.Infinity
public import TruthMines.Results.RelativeLehmer.Prime

/-!
# Comparing the two places

The normalization of the mean gives weight one to each rational
place. The product formula converts the mean of the pair energies
into the sum of the heights of the powered conjugates.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.RelativeLehmer

open Core.NumberTheory.Arith Emb Core.NumberTheory.TotallyPadic Real Finset
open scoped Classical

variable {p : Nat.Primes} {x : A}

lemma two_places {f : Emb A → ℝ} (hf : light f) {P B : ℝ}
    (hp : ∀ v : Emb A, v.base = some p → P ≤ f v)
    (ha : ∀ v : Emb A, v.base = none → B ≤ f v)
    (hu : ∀ v : Emb A, v.base ≠ none → 0 ≤ f v) :
    P + B ≤ mean A f := by
  let g := fun v : Emb A ↦ if v.base = some p then P else 0
  have hg : light g := by
    refine light_of_supported (some p) |P| ?_ (fun _ he ↦ ite_eq_right he)
    intro v
    unfold g
    split <;> simp
  have he : mean A g = P := by
    rw [mean_eq_of_supported (f := g) (some p) (fun _ h ↦ ite_eq_right h)]
    simp [g]
    exact localMean_const _
  refine (mean_add g (fun v ↦ v.arch B) |>.trans (by rw [he,mean_arch])).symm.le.trans
    (mean_mono (hg.add (light_arch _)) hf ?_)
  intro v
  by_cases hv : v.base = none
  · simpa only [g,arch,hv,reduceCtorEq,ite_false,ite_true,zero_add] using ha v hv
  · rw [arch,ite_eq_right hv,add_zero]
    unfold g
    split
    · exact hp v ‹_›
    · exact hu v hv

lemma mean_total (p : Nat.Primes) (x : A) (m : ℕ) :
    mean A (total p x m) =
      relativeDegree p x * (m:ℝ) *
        (2 * (∑ i ∈ range m, (p.val:ℝ)^i) * (relativeDegree p x * height x)) := by
  unfold total
  simp only [mean_sum,mean_block,← sum_mul,← mul_sum,sum_add_distrib,sum_const,
    card_range,nsmul_eq_mul]
  ring

theorem comparison (hx : Nontorsion x) (hs : Separated p x) {m : ℕ} (hm : 0 < m) :
    ((m:ℝ)^2-1)/3 * log p.val - 1 - log (relativeDegree p x * (m:ℝ)+1) ≤
      2 * (∑ i ∈ range m, (p.val:ℝ)^i) * (relativeDegree p x * height x) := by
  have H := two_places (p := p) (total_light p x m)
    (P := relativeDegree p x * (m:ℝ) * (((m:ℝ)^2-1)/3 * log p.val))
    (B := -((relativeDegree p x:ℝ)*m) * (1 + log (relativeDegree p x * (m:ℝ)+1)))
  have ht := H (by
    rintro ⟨q,σ⟩ hq
    change q = some p at hq
    subst q
    exact prime_total hx σ m) (by
    rintro ⟨q,σ⟩ hq
    change q = none at hq
    subst q
    exact arch_total hx hs σ hm) (fun _ hv ↦
      sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ block_finite p x _ _ hv)
  rw [mean_total] at ht
  have hn := relativeDegree_pos p x
  apply le_of_mul_le_mul_left _ (show 0 < relativeDegree p x * (m:ℝ) by positivity)
  linarith

end TruthMines.Results.RelativeLehmer
