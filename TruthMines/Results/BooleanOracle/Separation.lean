-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BooleanOracle.Hierarchy

/-!
# Separation for an arbitrary complete-language presentation

The difference operation already gives the full Boolean closure and all
header reductions. One more bounded projection yields a language differing
from every such reduction on infinitely many unary inputs. The same table
can simultaneously defeat any prescribed countable family of observers.
-/

@[expose] public section
namespace TruthMines.Results.BooleanOracle.Oracle
noncomputable section

structure Separation (F : Seeds) (P : Library) (M : ℕ → Observer) (δ : ℝ) (A : Table) : Prop where
  valid : Valid (tagged P) A
  collapse : boolean (innerClass F P A) = headerClass F P A ∧
    Difference (innerClass F P A) = headerClass F P A ∧
    Co (Difference (innerClass F P A)) = headerClass F P A ∧
    Difference (slots F A) = headerClass F P A
  strict : boolean (innerClass F P A) ⊂ hierarchy (innerClass F P A)
  positive : tally A ∈ hierarchy (innerClass F P A)
  negative : complement (tally A) ∈ hierarchy (innerClass F P A)
  outside : tally A ∉ boolean (innerClass F P A)
  wrong : ∀ X ∈ headerClass F P A, ∀ m, ∃ n, m < n ∧ X (ones n) ≠ tally A (ones n)
  defeats : ∀ i m, ∃ n, m < n ∧ δ < error (tagged P) (M i) A n

variable {F : Seeds} {P : Library} {M : ℕ → Observer} {δ : ℝ} {A : Table}

theorem of_diagonal (hδ : 0 ≤ δ) (h : Valid (tagged P) A)
    (hd : ∀ i m, ∃ n, m < n ∧ δ < error (tagged P) (together F P M i) A n) :
    Separation F P M δ A := by
  have hw (X : Language) (hx : X ∈ headerClass F P A) (m : ℕ) :
      ∃ n, m < n ∧ X (ones n) ≠ tally A (ones n) := by
    obtain ⟨e,he⟩ := hx
    obtain ⟨n,hn,hg⟩ := hd (Nat.pair 0 e.encode) m
    rw [together_header,error] at hg
    change δ < |yes ((tagged P).answer (e.apply F (ones n)) A) - yes (target A n)| at hg
    refine ⟨n,hn,fun hh ↦ ?_⟩
    rw [← he,hh,tally_ones _ (by omega),sub_self,abs_zero] at hg
    exact (not_lt_of_ge hδ) hg
  have hc := h.collapse F
  have ho : tally A ∉ boolean (innerClass F P A) := by
    rw [hc.1]
    intro hin
    obtain ⟨_,_,he⟩ := hw _ hin 0
    exact he rfl
  obtain ⟨hy,hn⟩ := h.tally_in F
  refine ⟨h,hc,⟨boolean_hierarchy _,fun hs ↦ ho (hs hy)⟩,hy,hn,ho,hw,fun i m ↦ ?_⟩
  simpa only [together_other] using hd (Nat.pair 1 i) m

/-- No hypothesis on the richness or mutual relationship of the three
enumerations. Each header reduction is added to the diagonal internally. -/
theorem separation (F : Seeds) (P : Library) (M : ℕ → Observer) :
    ∃ A, Separation F P M (5/12) A := by
  obtain ⟨A,h,hd⟩ := diagonal (tagged P) (together F P M)
  exact ⟨A,of_diagonal (by norm_num) h hd⟩

end
end TruthMines.Results.BooleanOracle.Oracle
