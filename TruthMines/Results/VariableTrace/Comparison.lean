module

public import TruthMines.Results.VariableTrace.Tests

/-!
# Point mass comparison with an unknown competing face
-/

@[expose] public section

namespace TruthMines.Results.VariableTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace CircularTrace PopulationTrace
open TruthMines.Core.InformationTheory.DeletionChannel.Words hiding channel
open scoped ComplexConjugate

variable {p : Parameter} {i j k l m n N R M r s d t u a b : ℕ}
variable {c δ ε E H B L K A S X Y W z : ℝ} {x y : Bits} {f g : Test}

variable {P Q : Population n} {T : Finset Bits} {F : Index → Test}

lemma Selects.lower (hs : Selects p x T f) (P : Population n) (hx : x ∈ words 2 n) :
    P.mass x ≤ (channel p P).E f := by
  rw [channel_mean]
  have hh := single_le_sum (f := fun u => P.mass u * (trace p u).E f)
    (fun u _ => mul_nonneg (P.nonneg u) (hs.nonneg u)) hx
  rwa [hs.at_target,mul_one] at hh

lemma Selects.exact_mass (hs : Selects p x T f) (hx : x ∈ words 2 n)
    (hq : ∀ u ∈ words 2 n, 0 < Q.mass u → u ∈ T) :
    (channel p Q).E f = Q.mass x := by
  rw [channel_mean,sum_eq_single_of_mem x hx,hs.at_target,mul_one]
  intro y hy hn
  rcases (Q.nonneg y).eq_or_lt with he|he
  · rw [← he,zero_mul]
  rw [hs.vanishes y (hq y hy he) hn,mul_zero]

lemma scaled (P : Population n) (h : ∀ x ∈ words 2 n,
    (trace p x).E g = c * (trace p x).E f) :
    (channel p P).E g = c * (channel p P).E f := by
  rw [channel_mean,channel_mean,mul_sum]
  exact sum_congr rfl fun x hx => by rw [h _ hx,mul_left_comm]

lemma mass_comparison (h : Tests p n k S F) (hq : Few Q k) (hx : x ∈ words 2 n)
    (hd : ∀ a ∈ indices n k, (channel p P).E (F a) - (channel p Q).E (F a) ≤ E) :
    P.mass x - Q.mass x ≤ exp (cost S k)*E := by
  obtain ⟨I,r,hi,hk,hr,ht⟩ := support_face hq
  have ha : (I,r,x) ∈ indices n k := mem_product.mpr ⟨mem_filter.mpr
    ⟨mem_powerset.mpr hi,hk⟩,mem_product.mpr ⟨hr,hx⟩⟩
  obtain ⟨f,hs,he⟩ := h.mean _ ha
  have hh := hd _ ha
  rw [scaled P he,scaled Q he,hs.exact_mass hx ht,← mul_sub,exp_neg] at hh
  exact (sub_le_sub (hs.lower P hx) (le_refl (Q.mass x))).trans ((inv_mul_le_iff₀ (exp_pos _)).mp hh)

lemma total_comparison (h : Tests p n k S F) (hp : Few P k) (hq : Few Q k) (hE : 0 ≤ E)
    (hd : ∀ a ∈ indices n k, (channel p P).E (F a) - (channel p Q).E (F a) ≤ E) :
    tv P Q ≤ (2:ℝ)^k * (exp (cost S k)*E) := by
  have he : tv P Q = tv Q P := by simp only [tv,abs_sub_comm (P.mass _) (Q.mass _)]
  rw [he,← surplus_mass]
  refine le_trans (b := ∑ _ ∈ surplus P Q, exp (cost S k)*E)
    (sum_le_sum fun x hx => mass_comparison h hq (surplus_subset _ _ hx) hd) ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast surplus_card (few_sparse hp) Q)
    (by positivity)

end

end TruthMines.Results.VariableTrace
