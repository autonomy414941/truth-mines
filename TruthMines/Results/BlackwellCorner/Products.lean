module

public import TruthMines.Results.BlackwellCorner.Partition

/-!
# Products and auxiliary messages

Both terminals recover the added labels. On removing a label from the
source we count it among the independent messages carried by the batch.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner

open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel.Corner Finset Filter Real
open scoped Classical
open TruthMines.Core.InformationTheory.UniformAverage
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

variable {Ω Γ X Y A B : Type} [Fintype Ω] [Fintype Γ] {P : Point}
  {x : Ω → X} {y : Ω → Y} {a : Γ → A} {b : Γ → B} {t r s t' r' s' : ℝ}

theorem Gain.relabel [Nonempty Ω] (h : Gain P a b t r s)
    {e : Ω ≃ Γ} (hx : Same e x a) (hy : Same e y b) : Gain P x y t r s := by
  obtain ⟨p,hp⟩ := hx.local_map.factor
  obtain ⟨q,hq⟩ := hy.local_map.factor
  let u (n : ℕ) := (Equiv.refl (Fin n)).arrowCongr e
  unfold Gain Finish at h ⊢
  rw [avg_equiv e _ _ hy.logCount_eq, avg_equiv e (logCount x) _ hx.logCount_eq]
  have hh := h.pull (fun n ↦ uniform_equiv (u n))
  have j := hh.pre (c := fun n ↦ block n x) (d := fun n ↦ block n y)
    (fun _ z ↦ p ∘ z) (fun _ z ↦ q ∘ z)
    (by intro n w; funext i; exact hp (w i)) (by intro n w; funext i; exact hq (w i))
  exact j.post (fun n _ ↦ (u n).symm) (fun n _ ↦ (u n).symm)
    (fun n ↦ (u n).symm_apply_apply) (fun n ↦ (u n).symm_apply_apply)

variable [Nonempty Ω] [Nonempty Γ]

private def separate (Ω Γ : Type) (n : ℕ) : Word (Ω × Γ) n ≃ Word Ω n × Word Γ n :=
  Equiv.arrowProdEquivProdArrow (Fin n) (fun _ ↦ Ω) (fun _ ↦ Γ)

theorem Gain.product (h : Gain P x y t r s) (j : Gain P a b t' r' s') :
    Gain P (Prod.map x a) (Prod.map y b) (t+t') (r+r') (s+s') := by
  have hu (n : ℕ) : Uniform (block n (Prod.fst : Ω × Γ → Ω)) := by
    intro g
    rw [avg_equiv (separate Ω Γ n) (fun z ↦ g (block n Prod.fst z)) (fun z ↦ g z.1) (fun _ ↦ rfl),avg_prod]
    simp
  have hv (n : ℕ) : Uniform (block n (Prod.snd : Ω × Γ → Γ)) := by
    intro g
    rw [avg_equiv (separate Ω Γ n) (fun z ↦ g (block n Prod.snd z)) (fun z ↦ g z.2) (fun _ ↦ rfl),avg_prod]
    simp
  unfold Gain Finish at *
  have hl := (h.pull hu).pre (c := fun n ↦ block n (Prod.map x a))
    (d := fun n ↦ block n (Prod.map y b))
    (fun n ↦ block n Prod.fst) (fun n ↦ block n Prod.fst) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hr := (j.pull hv).pre (c := fun n ↦ block n (Prod.map x a))
    (d := fun n ↦ block n (Prod.map y b))
    (fun n ↦ block n Prod.snd) (fun n ↦ block n Prod.snd) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  rw [avg_logCount_product,avg_logCount_product]
  apply ((hl.parallel hr).mono le_rfl (r' := r+r' - (avg (logCount y) + avg (logCount b)))
    (s' := s+s' - (avg (logCount x) + avg (logCount a))) (by linarith) (by linarith)).post
    (fun n _ ↦ (separate Ω Γ n).symm) (fun n _ ↦ (separate Ω Γ n).symm)
  all_goals intro n w; rfl

private def labelEquiv (Ω K : Type) (L R : Labels) (n : ℕ) :
    (Word Ω n × (Word K n × L.type) × R.type) ≃ Source (Word (Ω × K) n) L R where
  toFun w := (fun i ↦ (w.1 i,w.2.1.1 i),w.2.1.2,w.2.2)
  invFun v := (Prod.fst ∘ v.1,(Prod.snd ∘ v.1,v.2.1),v.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem Gain.unmark (h : Gain P (mark Γ x) (forget Γ y) t r s) : Gain P x y t r s := by
  have hc : logCount (forget Γ y) = logCount (Prod.map y (fun _ : Γ ↦ ())) := by
    apply logCount_equiv
    intro i j
    simp [forget, Prod.map]
  have he : logCount (fun _ : Γ ↦ ()) = fun _ ↦ log (mass Γ) := by
    funext w
    simp [logCount,count,mass]
  have hi : logCount (id : Γ → _) = fun _ ↦ 0 := by
    funext w
    rw [logCount,count_inj Function.injective_id]
    norm_num
  unfold Gain mark at h
  rw [hc,avg_logCount_product,avg_logCount_product,he,hi,avg_const,avg_const] at h
  intro δ hδ
  obtain ⟨q,L,R,hq,hL,hR,hm⟩ := h δ hδ
  refine ⟨q,_,_,hq,((load_words Γ).pair hL).mono (by linarith),hR.mono (by linarith),?_⟩
  intro u hu ε hε
  filter_upwards [hm u hu ε hε] with n hn
  obtain ⟨k,hk,hz⟩ := hn
  have j := Does.pull hz (uniform_equiv (labelEquiv Ω Γ (L n) (R n) n))
  have hj := j.pre
    (c := left (block n x) (pair (words Γ n) (L n)) (R n))
    (d := right (block n y) (pair (words Γ n) (L n)) (R n))
    (fun w ↦ (fun i ↦ (w.1 i,w.2.1 i),w.2.2)) id (fun _ ↦ rfl) (fun _ ↦ rfl)
  exact ⟨k,hk,hj.post (fun _ w ↦ (Prod.fst ∘ w.1,w.2))
    (fun _ w ↦ (Prod.fst ∘ w.1,Prod.snd ∘ w.1,w.2)) (fun _ ↦ rfl) (fun _ ↦ rfl)⟩

omit [Nonempty Γ] in
theorem Gain.replicate [Fintype X] [Fintype Y] (h : Gain P x y t r s) (k : ℕ) :
    Gain P (block k x) (block k y) (k*t) (k*r) (k*s) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_mul]
    apply finish_direct
    intro w v _
    exact funext fun i ↦ Fin.elim0 i
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,add_mul,add_mul,one_mul,one_mul,one_mul]
    let e : Word Ω (k+1) ≃ Word Ω k × Ω :=
      ⟨fun w ↦ (fun i ↦ w i.succ,w 0), fun z ↦ Fin.cons z.2 z.1,
        fun w ↦ by ext i; cases i using Fin.cases <;> simp, fun z ↦ by ext <;> simp⟩
    have same {T : Type} (u : Ω → T) : Same e (block (k+1) u) (Prod.map (block k u) u) := by
      intro i j
      constructor
      · intro h
        exact Prod.ext (funext fun l ↦ congrFun h l.succ) (congrFun h 0)
      · intro h
        funext l
        cases l using Fin.cases with
        | zero => exact congrArg Prod.snd h
        | succ l => exact congrFun (congrArg Prod.fst h) l
    exact (ih.product h).relabel (same x) (same y)

end TruthMines.BMC.Corner
