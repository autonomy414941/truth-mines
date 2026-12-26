module

public import TruthMines.Results.ErgoregionCurrents.Span

/-! Every Weyl value has a differential Bianchi prolongation with the specified stationary derivative. -/
@[expose] public noncomputable section
open Finset
namespace TruthMines.Results.ErgoregionCurrents

variable {C D : Four} {s : ℝ} {F : Two} {Y Z : Five}

theorem Jet.zero : Jet s F 0 0 := by
  refine ⟨Weyl.zero, Bianchi.zero, ?_⟩
  ext i j k l
  simp [action]

theorem Jet.add (h : Jet s F C Y) (g : Jet s F D Z) :
    Jet s F (C + D) (Y + Z) := by
  refine ⟨h.curvature.add g.curvature, h.derivative.add g.derivative, ?_⟩
  have e : action F (C + D) = action F C + action F D := by
    ext i j k l
    simp only [action, Pi.add_apply, ← sum_add_distrib]
    apply sum_congr rfl
    intro b _
    ring
  rw [Pi.add_apply, smul_add, e, add_add_add_comm, h.stationary, g.stationary, add_zero]

theorem Jet.smul (r : ℝ) (h : Jet s F C Y) : Jet s F (r • C) (r • Y) := by
  refine ⟨h.curvature.smul r, h.derivative.smul r, ?_⟩
  have e : action F (r • C) = r • action F C := by
    ext i j k l
    simp only [action, Pi.smul_apply, smul_eq_mul, mul_sum]
    apply sum_congr rfl
    intro b _
    ring
  rw [Pi.smul_apply, smul_comm s r, e, ← smul_add, h.stationary, smul_zero]

theorem Jet.sub (h : Jet s F C Y) (g : Jet s F D Z) :
    Jet s F (C - D) (Y - Z) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using h.add (g.smul (-1))

private theorem prescribe (h : Weyl C) : ∃ Y, Bianchi Y ∧ Y 4 = C := by
  have h' := span_transverse h
  clear h
  induction h' using Submodule.span_induction with
  | mem D hd =>
    obtain ⟨ξ,hn,_,hb⟩ := hd
    exact ⟨_, hb.smul (ξ 4)⁻¹, inv_smul_smul₀ hn _⟩
  | zero => exact ⟨_, Bianchi.zero, rfl⟩
  | add C D _ _ hc hd =>
    obtain ⟨A,ha,rfl⟩ := hc
    obtain ⟨B,hb,rfl⟩ := hd
    exact ⟨_,ha.add hb,rfl⟩
  | smul r C _ hc =>
    obtain ⟨A,ha,rfl⟩ := hc
    exact ⟨_,ha.smul r,rfl⟩

theorem prolong (hs : s ≠ 0) (hf : skew F) (h : Weyl C) : ∃ Y, Jet s F C Y := by
  obtain ⟨Y,hy,e⟩ := prescribe (h.action_mem hf)
  refine ⟨_, h, hy.smul (-s⁻¹), ?_⟩
  rw [Pi.smul_apply, e, neg_smul, smul_neg, smul_inv_smul₀ hs, neg_add_cancel]

end TruthMines.Results.ErgoregionCurrents
