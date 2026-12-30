module

public import TruthMines.Results.CancellativeDensity.Weights
public import TruthMines.Core.Combinatorics.BinomialMode

/-!
# Optimal exponential upper bound at every density up to one half

For two k-uniform cancellative families, use w=2k/n and
x=y=1−k/n. The binomial term at k is a mode. Thus the loss
in passing to the exact binomial coefficient is only n+1
per family.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Cancellative.Density

open Finset Real
open TruthMines.Core.Combinatorics.CancellativeFamily
open scoped Classical

variable {I : Type*} [DecidableEq I] {F G : Finset (Finset I)} {s : Finset I} {w x y : I → ℝ}
variable {n k : ℕ}

private theorem layer (hf : F ⊆ s.powerset) (hk : ∀ a ∈ F, a.card = k) (p : ℝ) :
    total s F (fun _ ↦ 2*p) (fun _ ↦ 1-p) =
      F.card * 2^k * (p^k * (1-p)^(s.card-k)) := by
  have he (a : Finset I) (ha : a ∈ F) :
      term s (fun _ ↦ 2*p) (fun _ ↦ 1-p) a = (2*p)^k * (1-p)^(s.card-k) := by
    have hu := mem_powerset.mp (hf ha)
    have h₁ : s.filter (fun i ↦ i ∈ a) = a := by
      ext i
      exact mem_filter.trans (and_iff_right_of_imp fun hi ↦ hu hi)
    have h₂ : s.filter (fun i ↦ i ∉ a) = s \ a := by
      ext i
      exact mem_filter.trans mem_sdiff.symm
    rw [term,prod_ite,h₁,h₂,prod_const,prod_const,card_sdiff_of_subset hu,hk a ha]
  rw [total,sum_congr rfl he,sum_const,nsmul_eq_mul,mul_pow]
  ring

theorem fixed_weight {p : ℝ} (hp : 0 ≤ p) (hp' : 2*p ≤ 1) (hf : F ⊆ s.powerset)
    (hg : G ⊆ s.powerset) (hk : ∀ a ∈ F, a.card = k) (hl : ∀ b ∈ G, b.card = k)
    (hd : Decodes F G) (hd' : Decodes G F) :
    (F.card : ℝ) * G.card * (2^k)^2 * (p^k * (1-p)^(s.card-k))^2 ≤ 1 := by
  have hh := partition (w := fun _ ↦ 2*p) (x := fun _ ↦ 1-p) (y := fun _ ↦ 1-p)
    (fun _ ↦ by positivity) (fun _ _ ↦ hp') (fun _ ↦ by linarith) (fun _ ↦ by linarith)
    (fun _ _ ↦ by ring) hf hg hd hd'
  rw [layer hf hk,layer hg hl] at hh
  linarith only [hh]

theorem mode (hk : 2*k ≤ n) :
    let p := (k:ℝ)/n
    0 ≤ p ∧ 2*p ≤ 1 ∧
      1 ≤ ((n:ℝ)+1) * n.choose k * (p^k * (1-p)^(n-k)) := by
  dsimp only
  by_cases hn : n=0
  · have hh : k=0 := by omega
    simp [hn,hh]
  have hu : k ≤ n := by omega
  have ht := Core.Combinatorics.BinomialMode.peak (u := k) (v := n-k) (m := k) (n := n)
    (by omega) hu (by rw [Nat.add_sub_of_le hu]; nlinarith)
    (by rw [Nat.add_sub_of_le hu]; nlinarith)
  rw [Nat.add_sub_of_le hu,Core.Combinatorics.BinomialMode.term] at ht
  have hp : (0:ℝ) < n := by positivity
  refine ⟨by positivity,?_,?_⟩
  · rw [← mul_div_assoc,div_le_iff₀ hp,one_mul]
    exact_mod_cast hk
  rw [show 1-(k:ℝ)/n = (↑(n-k) : ℝ)/n by rw [Nat.cast_sub hu,sub_div,div_self hp.ne'],
    div_pow,div_pow,div_mul_div_comm,← pow_add,Nat.add_sub_of_le hu,
    ← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
  have h : (n:ℝ)^n ≤ (n+1:ℝ) * ((k:ℝ)^k * (↑(n-k) : ℝ)^(n-k) * n.choose k) := by
    exact_mod_cast ht
  linarith only [h]

end TruthMines.Cancellative.Density
