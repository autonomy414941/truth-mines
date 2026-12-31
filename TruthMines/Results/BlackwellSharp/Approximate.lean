module

public import TruthMines.Results.BlackwellSharp.Yield

/-!
# Freely varying the opening and exceptional probabilities

The finite source theorem fixes the slot alphabet first. Both message
alphabet ratios can then be approximated independently at any prescribed
accuracy. Only the opening ratio is subject to the room constraint.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner.Sharp

open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel TruthMines.Core.InformationTheory.BinaryMultiplyingChannel.Corner Finset Filter Real
open scoped Classical

open scoped Topology

variable {q β d p x : ℝ}

private theorem fraction {F : ℝ → Prop} (hp : 0 < p) (hp' : p < 1)
    (h : ∀ᶠ t in 𝓝 p, F t) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ (a:ℝ)/(a+b) < p ∧ F ((a:ℝ)/(a+b)) := by
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp h
  obtain ⟨a,b,ha,hb,hx,ht⟩ := inside (le_max_left 0 (p-δ)) (max_lt hp (by linarith)) hp'.le
  refine ⟨a,b,ha,hb,ht,hd ?_⟩
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [le_max_right 0 (p-δ)]

private theorem for_fraction (h : Scheme q β d) (hq : 0 < q) (hb : 0 ≤ β) (hd : 0 < d)
    (hp : 0 < p) (hp' : p < 1) (hf : d*p < 1) {a b : ℕ} (ha : 0 < a) (hb' : 0 < b) :
    let x := (a:ℝ)/(a+b)
    Rates (send q β p x) (receive q β p x) (1+p*β) := by
  let x := (a:ℝ)/(a+b)
  dsimp only
  intro u hu l hl r hr
  have hc : Continuous (fun t ↦ send q β t x) := by unfold send; fun_prop
  have hc' : Continuous (fun t ↦ receive q β t x) := by unfold receive; fun_prop
  have he : ∀ᶠ t in 𝓝 p, l < send q β t x ∧ r < receive q β t x :=
    (hc.continuousAt.eventually (lt_mem_nhds hl)).and
      (hc'.continuousAt.eventually (lt_mem_nhds hr))
  obtain ⟨i,j,hi,hj,ht,h₁,h₂⟩ := fraction hp hp' he
  have : Nonempty (Fin i) := Fin.pos_iff_nonempty.mp hi
  have : Nonempty (Fin j) := Fin.pos_iff_nonempty.mp hj
  have : Nonempty (Fin a) := Fin.pos_iff_nonempty.mp ha
  have : Nonempty (Fin (a+b)) := Fin.pos_iff_nonempty.mp (by omega)
  have hh := h.finite hq hb (Fin i) (Fin j) (Fin (a+b)) (Fin a)
    (by simpa [mass] using (mul_lt_mul_of_pos_left ht hd).trans hf)
  simp only [mass,Fintype.card_fin,Nat.cast_add] at hh
  exact hh u ((add_le_add_right (mul_le_mul_of_nonneg_right ht.le hb) 1).trans_lt hu)
    l h₁ r h₂

theorem Scheme.rates (h : Scheme q β d) (hq : 0 < q) (hb : 0 ≤ β) (hd : 0 < d)
    (hp : 0 < p) (hp' : p < 1) (hf : d*p < 1) (hx : 0 < x) (hx' : x < 1) :
    Rates (send q β p x) (receive q β p x) (1+p*β) := by
  intro u hu l hl r hr
  have hc : ContinuousAt (fun t ↦ send q β p t) x := by
    unfold send front ent
    fun_prop (disch := positivity)
  have hc' : ContinuousAt (fun t ↦ receive q β p t) x := by
    unfold receive backRate
    fun_prop (disch := positivity)
  have he : ∀ᶠ t in 𝓝 x, l < send q β p t ∧ r < receive q β p t :=
    (hc.eventually (lt_mem_nhds hl)).and (hc'.eventually (lt_mem_nhds hr))
  obtain ⟨a,b,ha,hb',_,h₁,h₂⟩ := fraction hx hx' he
  exact for_fraction h hq hb hd hp hp' hf ha hb' u hu l h₁ r h₂

end TruthMines.BMC.Corner.Sharp
