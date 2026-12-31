module

public import TruthMines.Results.BlackwellSharp.Keys
public import TruthMines.Results.BlackwellSharp.Bins

/-!
# Posterior sources

Once a row and a query result are public, the remaining state consists
of the unused tapes and a restriction of the original right data. Its
index is the old index restricted to that subset.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner.Sharp

open Finset Filter Real
open scoped Classical
open TruthMines.Core.InformationTheory.UniformAverage
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

variable {T R J K S A : Type} [Fintype R] [Fintype J] [DecidableEq J] [Fintype T]
  {Z : Ticket} {P : Point} {t : ℝ} {j : R → J}

theorem Available.extend [Fintype K] [AddCommGroup K] [Nonempty R] {n : ℕ}
    (h : Available Z P (Word K n) j t) : Available Z P (Word K (n+1)) j t := by
  apply Sealed.use j (fun _ : Unit ↦ fun _ ↦ ()) (fun _ ↦ (0:K))
    (fun _ _ _ ↦ Subsingleton.elim _ _)
  let e : Stage (Word K n) Unit R J ≃ SourceKeys (Word K n) R J :=
    ⟨fun w ↦ (w.1,w.2.2),fun w ↦ (w.1,(),w.2),fun _ ↦ rfl,fun _ ↦ rfl⟩
  apply Use.relabel h (e := e)
  · intro w v; simp [row,e]
  · intro w v; simp [col,pick,e]

private def restrictEquiv (T J : Type) (f : R → Bool) (b : Bool) :
    {w : SourceKeys T R J // f w.2 = b} ≃ SourceKeys T {r // f r = b} J where
  toFun w := (w.val.1,⟨w.val.2,w.property⟩)
  invFun v := ⟨(v.1,v.2.val),v.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem Available.split [Nonempty T] [Nonempty R] (f : R → Bool) {g : Bool → ℝ}
    (h : ∀ b, Nonempty {r // f r = b} → Available Z P T (piece f b j) (g b)) :
    Available Z P T j (avg (g ∘ f)) := by
  let a (w : SourceKeys T R J) := f w.2
  have he : avg (g ∘ a) = avg (g ∘ f) := by
    rw [avg_prod]
    exact avg_const (α := J → T) (avg (g ∘ f))
  rw [← he]
  apply right_split (g := g) (f := a)
    (fun _ _ eq ↦ congrArg f (congrArg Prod.fst eq))
  intro b hb
  have h₀ : Nonempty {r // f r = b} := hb.map (fun w ↦ ⟨w.val.2,w.property⟩)
  apply Use.inst
  apply Use.relabel (h b h₀) (e := restrictEquiv T J f b) (fun _ _ ↦ Iff.rfl)
  intro w v
  simp [pick,branch,piece,restrictEquiv,Subtype.ext_iff]

variable [Fintype S] [Nonempty S] [Nonempty T] [Nonempty R]
  {u : S → Bool} {v : R → T → A → Bool} {f : S → J → A}

def result (e : S → R → Bool) (w : Stage T S R J) := e w.2.1 w.2.2

private def after (T J : Type) (e : S → R → Bool) (b : Bool) (s : S) :
    {w : {w : Stage T S R J // result e w = b} // w.val.2.1 = s} ≃
      SourceKeys T {r // e s r = b} J where
  toFun w := (w.val.val.1,⟨w.val.val.2.2,(congrArg (fun z ↦ e z w.val.val.2.2) w.property.symm).trans w.val.property⟩)
  invFun z := ⟨⟨(z.1,s,z.2.val),z.2.property⟩,rfl⟩
  left_inv w := by
    refine Subtype.ext (Subtype.ext (Prod.ext rfl (Prod.ext ?_ rfl)))
    exact w.property.symm
  right_inv _ := rfl

omit [Nonempty S] [Nonempty T] [Nonempty R] in
private theorem after_gain (e : S → R → Bool) (f : S → J → A) (b : Bool) (s : S)
    (hn : Nonempty {w : {w : Stage T S R J // result e w = b} // w.val.2.1 = s})
    (h : Available Z P T (piece (e s) b j) t) :
    Use Z P (piece (fun w : {w : Stage T S R J // result e w = b} ↦ w.val.2.1) s (piece (result e) b row))
      (piece (fun w : {w : Stage T S R J // result e w = b} ↦ w.val.2.1) s (piece (result e) b (col j f))) t := by
  apply Use.relabel h (e := after T J e b s)
  · intro w v
    simp [piece,branch,row,w.property,v.property,after]
  · intro w v
    simp [piece,branch,col,pick,after,w.property,v.property,Subtype.ext_iff]
    intro he
    simp [he]

theorem mean_pieces {Ω I : Type} [Fintype Ω] [Nonempty Ω] [Fintype I] (f : Ω → I) (a : Ω → ℝ) :
    avg ((fun i ↦ avg (piece f i a)) ∘ f) = avg a := by
  rw [← portion_average]
  apply mul_left_cancel₀ (mass_pos Ω).ne'
  rw [mul_sum,Fintype.card_mul_expect]
  simp_rw [← mul_assoc,mass_portion,Fintype.card_mul_expect]
  exact Fintype.sum_fiberwise f a

theorem avg_inst {Δ : Type} {s₁ s₂ : Fintype Δ} (g : Δ → ℝ) :
    Finset.expect (@Finset.univ Δ s₁) g = Finset.expect (@Finset.univ Δ s₂) g := by
  rw [Subsingleton.elim s₁ s₂]

theorem stage (e : S → R → Bool) (f : S → J → A) (u : S → Bool) (v : R → A → Bool)
    (hv : ∀ s r, (u s && v r (f s (j r))) = e s r)
    (h₁ : Z.forward ≤ avg (surprise (result e (T := T)) (col j f)))
    (h₂ : Z.reverse ≤ avg (surprise (result e (T := T) (J := J)) row))
    (g : S → Bool → ℝ)
    (h : ∀ s b, Nonempty {r // e s r = b} → Available Z P T (piece (e s) b j) (g s b)) :
    Use Z P (row (T := T)) (col j f) (1 + avg (fun s ↦ avg (fun r ↦ g s (e s r)))) := by
  let a (w : Stage T S R J) := g w.2.1 (result e w)
  let F : Stage T S R J → Bool := result e
  have he : avg ((fun b ↦ avg (piece F b a)) ∘ F) =
      avg (fun s ↦ avg (fun r ↦ g s (e s r))) := by
    refine Eq.trans ?_ ((mean_pieces F a).trans ?_)
    · apply congrArg avg
      funext w
      exact avg_inst _
    rw [avg_prod]
    simp only [a,result,avg_prod (α := S),avg_const]
  rw [← he]
  apply plus_query F (fun a ↦ u a.2) (fun b ↦ v b.1 b.2.2) (fun w ↦ hv _ _)
    h₁ h₂ (g := fun b ↦ avg (piece F b a))
  intro b hb
  let z (w : {w // F w = b}) := w.val.2.1
  have hz : avg (piece F b a) = avg ((fun s ↦ g s b) ∘ z) := by
    congr 1
    funext w
    change g _ (F w.val) = _
    rw [w.property]
    rfl
  rw [hz]
  apply left_split (f := z) (g := fun s ↦ g s b)
    (fun _ _ eq ↦ congrArg Prod.snd eq)
  intro s hs
  have he' : Nonempty {r // e s r = b} :=
    hs.map (fun w ↦ (after T J e b s w).2)
  exact Use.inst (after_gain e f b s hs (h s b he'))

end TruthMines.BMC.Corner.Sharp
