module
public import TruthMines.Results.DistributedReadoutBarrier.PortLoss
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One unchecked outgoing packet per inspected group can be restricted
simultaneously, without worsening another group's estimate. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {n b d c q : ℕ}

open Function (update)

variable {P Q : Port d} {i j : Fin b} {v : Vec b d c q}

variable {W : Network n b d c q} {J : Finset (Fin b)} {ρ : Fin b → ℝ} {B τ : ℝ}

private theorem combine (hg : W.grouped J ρ B) {G : Op (Space b d c q)}
    (hv : G *ᵥ v = 0) {C : ℝ} (ok : Fin b → Port d → Prop)
    (exists_ok : ∀ i ∈ J, ∃ P, ok i P)
    (original : ∀ i ∈ J, ∀ P, ok i P →
      P.fixedAtZero i v ∧ W.loss J i (P.retain i v) ≤ C)
    (comm : ∀ i ∈ J, ∀ P, ok i P → ∀ u : Vec b d c q,
      G *ᵥ P.retain i u = P.retain i (G *ᵥ u))
    (S : Finset (Fin b)) (hS : S ⊆ J) :
    ∃ u : Vec b d c q, G *ᵥ u = 0 ∧ (∀ z, u (0,z) = v (0,z)) ∧
      (∀ i ∈ S, W.loss J i u ≤ C) ∧
      ∀ i ∈ J, i ∉ S → ∀ P, ok i P →
        P.fixedAtZero i u ∧ W.loss J i (P.retain i u) ≤ C := by
  induction S using Finset.induction_on with
  | empty => exact ⟨v,hv,fun _ => rfl,by simp,fun i hi _ => original i hi⟩
  | @insert i S hi ih =>
    have hiJ := hS (mem_insert_self i S)
    obtain ⟨u,hu,hz,hs,hr⟩ := ih (fun _ he => hS (mem_insert_of_mem he))
    obtain ⟨P,hP⟩ := exists_ok i hiJ
    obtain ⟨hp,hb⟩ := hr i hiJ hi P hP
    refine ⟨P.retain i u,?_,?_,?_,?_⟩
    · rw [comm i hiJ P hP, hu, Port.retain_zero]
    · intro z
      exact (hp 0 rfl z).trans (hz z)
    · intro j hj
      rcases mem_insert.mp hj with h|h
      · subst j
        exact hb
      · have hn : i ≠ j := fun e => hi (e.symm ▸ h)
        exact (loss_contract hg hiJ hn hp).trans (hs j h)
    · intro j hj h Q hQ
      have hn : j ≠ i := fun e => h (mem_insert.mpr (Or.inl e))
      obtain ⟨hq,hbq⟩ := hr j hj (fun he => h (mem_insert_of_mem he)) Q hQ
      refine ⟨Port.fixed_after hn hq P,?_⟩
      rw [Q.commute P hn]
      exact (loss_contract hg hiJ hn.symm (Port.fixed_after hn.symm hp Q)).trans hbq

public theorem restrict_ports {A : Instance n} (hW : W.realizes A) (x : Input n)
    {H : Op (Space b d c q)} {a : Bias c} (hd : 0 < d) (hB : 0 ≤ B) (ht : 0 ≤ τ)
    (hg : W.grouped J ρ B) (ho : W.openPorts H J a τ) :
    ∃ u : Vec b d c q, H *ᵥ W.decorate a u = 0 ∧
      (∀ z, u (0,z) = W.raw x (0,z)) ∧
      ∀ i ∈ J, W.loss J i u ≤ (2 * B * τ) * (1+B)^J.card := by
  obtain ⟨G,_,_,hG,he,hports⟩ := ho
  let ok (i : Fin b) (P : Port d) : Prop := (P.kept.card : ℝ) ≤ τ * (P.k+1 : ℝ) ∧
    (∀ v, G *ᵥ P.retain i v = P.retain i (G *ᵥ v)) ∧ ∀ y, P.encoded i (W.raw y)
  have base : ∀ i ∈ J, ∀ P, ok i P →
      P.fixedAtZero i (W.raw x) ∧
      W.loss J i (P.retain i (W.raw x)) ≤ (2 * B * τ) * (1+B)^J.card := by
    intro i hi P hp
    have hv (f) : massAt (W.raw x) f = 1 := hW.2.2.2.1 x f
    exact ⟨Port.fixed (hp.2.2 x), loss_projected hW.2.2.1 hd hB ht hg hi hp.1 (hp.2.2 x) hv⟩
  obtain ⟨u,hu,h0,hb,_⟩ :=
    combine hg (hG x) ok hports base (fun _ _ _ hp => hp.2.1) J (Subset.refl J)
  exact ⟨u,(he u).mpr hu,h0,hb⟩

public theorem loss_total (hc : J.card ≤ 2) (hB : 0 ≤ B) (ht : 0 ≤ τ)
    (h : ∀ i ∈ J, W.loss J i v ≤ (2 * B * τ) * (1+B)^J.card) :
    ∑ i ∈ J, W.loss J i v ≤ 4 * B * (1+B)^2 * τ := by
  have hl : (J.card : ℝ) ≤ 2 := by exact_mod_cast hc
  have he : (1+B)^J.card ≤ (1+B)^2 := pow_le_pow_right₀ (by simp [hB]) hc
  calc
    _ ≤ ∑ _i ∈ J, (2 * B * τ) * (1+B)^J.card := sum_le_sum h
    _ = (J.card : ℝ) * ((2*B*τ) * (1+B)^J.card) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 * ((2 * B * τ) * (1+B)^2) :=
      mul_le_mul hl (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity) (by norm_num)
    _ = _ := by ring

end
end TruthMines.Results.DistributedReadoutBarrier
