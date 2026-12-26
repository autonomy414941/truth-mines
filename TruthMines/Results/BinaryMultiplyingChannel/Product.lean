module

public import TruthMines.Results.BinaryMultiplyingChannel.Relabel

/-!
# Independent products

The terminals can run separate protocols on the two factors. This gives
a lower bound on credit for any product. For an identical power the
reblocking inequality gives the reverse bound as well.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC

open Finset Filter Real
open scoped Classical
open TruthMines.Core.InformationTheory.UniformAverage

variable {Ω Γ X Y A B : Type} {x : Ω → X} {y : Ω → Y} {a : Γ → A} {b : Γ → B}

theorem Joint.product (h : Joint x y) (j : Joint a b) :
    Joint (Prod.map x a) (Prod.map y b) := by
  rintro ⟨i, k⟩ ⟨l, m⟩ e
  simp only [both, Prod.map_apply, Prod.mk.injEq] at e
  exact Prod.ext (h (Prod.ext e.1.1 e.2.1)) (j (Prod.ext e.1.2 e.2.2))

variable [Fintype Ω] [Fintype Γ]

theorem logCount_product (x : Ω → X) (a : Γ → A) (z : Ω × Γ) :
    logCount (Prod.map x a) z = logCount x z.1 + logCount a z.2 := by
  have hc : count (Prod.map x a) (Prod.map x a z) =
      count x (x z.1) * count a (a z.2) := by
    unfold count
    rw [← card_product]
    congr 1
    ext ⟨i, j⟩
    simp [Prod.map]
  rw [logCount, hc, Nat.cast_mul, log_mul (count_pos _ _).ne' (count_pos _ _).ne']
  rfl

variable [Nonempty Ω] [Nonempty Γ]

theorem avg_logCount_product (x : Ω → X) (a : Γ → A) :
    avg (logCount (Prod.map x a)) = avg (logCount x) + avg (logCount a) := by
  rw [avg_prod]
  simp only [logCount_product, avg_add (fun _ ↦ _) (logCount a), avg_const,
    avg_add (logCount x) (fun _ ↦ avg (logCount a))]

omit [Nonempty Ω] in
private theorem uniform_block_fst (n : ℕ) :
    Uniform (block n (Prod.fst : Ω × Γ → Ω)) := by
  intro f
  rw [avg_equiv (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ ↦ Ω) (fun _ ↦ Γ))
    (fun z ↦ f (block n Prod.fst z)) (fun z ↦ f z.1) (fun _ ↦ rfl), avg_prod]
  simp

omit [Nonempty Γ] in
private theorem uniform_block_snd (n : ℕ) :
    Uniform (block n (Prod.snd : Ω × Γ → Γ)) := by
  intro f
  rw [avg_equiv (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ ↦ Ω) (fun _ ↦ Γ))
    (fun z ↦ f (block n Prod.snd z)) (fun z ↦ f z.2) (fun _ ↦ rfl), avg_prod]
  simp

omit [Nonempty Ω] [Nonempty Γ] in
private theorem Exchange.project {r : ℝ} (h : Exchange x y r) (u : Γ → Ω)
    (hu : ∀ n, Uniform (block n u)) (p : A → X) (q : B → Y)
    (hp : ∀ w, p (a w) = x (u w)) (hq : ∀ w, q (b w) = y (u w)) :
    Within (samples a b) (samples b a) (samples u u) (samples u u) r := by
  intro s hs ε hε
  filter_upwards [h s hs ε hε] with n hn
  obtain ⟨k, hk, j⟩ := hn
  refine ⟨k, hk, ?_⟩
  apply (j.pull ((hu n).prod (hu n))).pre
    (fun z ↦ (p ∘ z.1, q ∘ z.2)) (fun z ↦ (q ∘ z.1, p ∘ z.2))
  all_goals
    intro w
    ext i <;> simp [hp, hq, samples, block]

variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

theorem Joint.product_credit (h : Joint x y) (j : Joint a b) :
    credit x y + credit a b ≤ credit (Prod.map x a) (Prod.map y b) := by
  have h₁ := h.optimal.project (a := Prod.map x a) (b := Prod.map y b)
    Prod.fst uniform_block_fst Prod.fst Prod.fst (fun _ ↦ rfl) (fun _ ↦ rfl)
  have h₂ := j.optimal.project (a := Prod.map x a) (b := Prod.map y b)
    Prod.snd uniform_block_snd Prod.snd Prod.snd (fun _ ↦ rfl) (fun _ ↦ rfl)
  let combine {n : ℕ} (z : Twin Ω n × Twin Γ n) : Twin (Ω × Γ) n :=
    (fun i ↦ (z.1.1 i, z.2.1 i), fun i ↦ (z.1.2 i, z.2.2 i))
  have hh : Exchange (Prod.map x a) (Prod.map y b) (cost x y + cost a b) :=
    (h₁.parallel h₂).post (fun _ _ ↦ combine) (fun _ _ ↦ combine)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  rw [credit, credit, credit, avg_logCount_product, avg_logCount_product]
  linarith [cost_le hh]

omit [Fintype X] [Nonempty Ω] [Fintype Ω] in
private theorem same_cons (x : Ω → X) (n : ℕ) :
    Same (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Ω)) (Prod.map x (block n x))
      (block (n + 1) x) := by
  rintro ⟨w, a⟩ ⟨v, b⟩
  simp only [Prod.map_apply, Prod.mk.injEq, block, funext_iff, Function.comp_apply,
    Fin.forall_fin_succ]
  simp

theorem Joint.repeat_credit (h : Joint x y) (k : ℕ) :
    k * credit x y ≤ credit (block k x) (block k y) := by
  induction k with
  | zero => simpa using (h.block_joint 0).credit_nonneg
  | succ k ih =>
    rw [← credit_congr _ (same_cons x k) (same_cons y k)]
    refine le_trans ?_ (h.product_credit (h.block_joint k))
    push_cast
    linarith

end TruthMines.BMC
