module

public import TruthMines.Results.BinaryMultiplyingChannel.Power

/-!
# Relabelling sources

Only the two equivalence relations on the sample space matter. In particular
one can switch freely between a conditional code and a code for a product
to which its two observation partitions correspond.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC

open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel Finset Filter
open scoped Classical
open TruthMines.Core.InformationTheory.UniformAverage

variable {Ω Γ X Y A B : Type} {x : Ω → X} {y : Ω → Y} {a : Γ → A} {b : Γ → B}

/-- Equality of the observation partitions along a bijection. -/
def Same (e : Ω ≃ Γ) (x : Ω → X) (a : Γ → A) : Prop :=
  ∀ i j, x i = x j ↔ a (e i) = a (e j)

theorem Same.symm {e : Ω ≃ Γ} (h : Same e x a) : Same e.symm a x := by
  intro i j
  simpa using (h (e.symm i) (e.symm j)).symm

theorem Same.local_map {e : Ω ≃ Γ} (h : Same e x a) : Local x (a ∘ e) :=
  fun i j ↦ (h i j).mp

theorem Local.block_map {z : Ω → A} (h : Local x z) (n : ℕ) :
    Local (block n x) (block n z) :=
  fun _ _ he ↦ funext fun i ↦ h _ _ (congrFun he i)

variable [Fintype Ω] [Fintype Γ]

theorem Same.logCount_eq {e : Ω ≃ Γ} (h : Same e x a) (w : Ω) :
    logCount x w = logCount a (e w) := by
  have he : count x (x w) = count a (a (e w)) := by
    have hh := Fintype.card_congr (e.subtypeEquiv
      (p := fun v ↦ x v = x w) (q := fun v ↦ a v = a (e w)) (fun v ↦ h v w))
    simpa [Fintype.card_subtype, count] using hh
  rw [logCount, he, logCount]

theorem Exchange.relabel [Nonempty Ω] {r : ℝ} (h : Exchange a b r)
    {e : Ω ≃ Γ} (hx : Same e x a) (hy : Same e y b) : Exchange x y r := by
  obtain ⟨p, hp⟩ := hx.local_map.factor
  obtain ⟨q, hq⟩ := hy.local_map.factor
  intro s hs ε hε
  filter_upwards [h s hs ε hε] with n hn
  obtain ⟨k, hk, j⟩ := hn
  let u := (Equiv.refl (Fin n)).arrowCongr e
  let v := u.prodCongr u
  have ht := j.pull (uniform_equiv v)
  have hc : Does (samples x y n) (samples y x n) v v k ε := by
    apply ht.pre (fun w ↦ (p ∘ w.1, q ∘ w.2)) (fun w ↦ (q ∘ w.1, p ∘ w.2))
    all_goals
      intro w
      ext i <;> simp [samples, hp, hq, v, u]
  exact ⟨k, hk, hc.post (fun _ ↦ v.symm) (fun _ ↦ v.symm) v.symm_apply_apply
    v.symm_apply_apply⟩

theorem credit_congr [Nonempty Ω] (e : Ω ≃ Γ) (hx : Same e x a) (hy : Same e y b) :
    credit x y = credit a b := by
  have : Nonempty Γ := Nonempty.map e inferInstance
  have hc : cost x y = cost a b := by
    unfold cost
    congr 1
    ext r
    exact ⟨fun h ↦ Exchange.relabel h hx.symm hy.symm, fun h ↦ Exchange.relabel h hx hy⟩
  rw [credit, credit, hc, avg_equiv e _ _ hx.logCount_eq, avg_equiv e _ _ hy.logCount_eq]

theorem total_congr (e : Ω ≃ Γ) (hx : Same e x a) (hy : Same e y b) :
    total x y = total a b := by
  rw [total, total, mass, mass, Fintype.card_congr e]
  cases isEmpty_or_nonempty Ω with
  | inl he => simp [← Fintype.card_congr e]
  | inr hn => rw [credit_congr e hx hy]

end TruthMines.BMC
