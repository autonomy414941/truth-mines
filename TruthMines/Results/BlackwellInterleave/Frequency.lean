module

public import TruthMines.Results.BlackwellInterleave.Supply

/-!
# Frequency of usable rearrangements

Disclose just the two counts. On typical counts there is enough of both
kinds of symbol in each list. Otherwise use direct exchange.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner.Interleave

open Finset Filter Real
open scoped Classical
open TruthMines.Core.InformationTheory.UniformAverage
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

namespace Lists

variable {Ω Γ X Y A B I J : Type} {m n r s : ℕ} {d δ : ℝ}

def Room (m : ℕ) (I : Type) [Fintype I] (r : ℕ) (p δ : ℝ) :=
  ∀ i : Fin (m+1), Around p δ i → Fits I r i

def shortage [Fintype Ω] (F : Ω → Prop) (m : ℕ) (δ : ℝ) :=
  avg (fun w : Word Ω m ↦ ind (¬Around (portion F) δ (level F w)))

variable [Fintype Ω] [Fintype Γ] [Nonempty Ω] [Nonempty Γ]
  [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {x : Ω → X} {y : Ω → Y} {a : Γ → A} {b : Γ → B}

theorem use_lists (F : Ω → Prop) (G : Γ → Prop) (T : Layout I J)
    (hxy : Joint x y) (hab : Joint a b) (hx : Local x F) (ha : Local a G)
    (ht : ∀ u v, T u v → weight u = r ∧ weight v = s) (hp : ∃ u v, T u v)
    (h : Profit (branch (layout F G T) (view I J x a)) (branch (layout F G T) (view I J y b)) d)
    (hi : Room m I r (portion F) δ) (hj : Room n J s (portion G) δ)
    (hu : shortage F m δ ≤ δ) (hv : shortage G n δ ≤ δ) (hd : 0 ≤ d) :
    Profit (read m n x a) (read m n y b) (d * (1-2*δ)) := by
  let l (i : Fin (m+1)) := ind (¬Around (portion F) δ i)
  let t (j : Fin (n+1)) := ind (¬Around (portion G) δ j)
  let g (k : Counts m n) := d * (1-(l k.1 + t k.2))
  have hl : Local (read m n x a) (counts F G) := by
    intro w v hw
    have h₁ : F ∘ w.1 = F ∘ v.1 := hx.block_map m _ _ (congrArg Prod.fst hw)
    have h₂ : G ∘ w.2 = G ∘ v.2 := ha.block_map n _ _ (congrArg Prod.snd hw)
    apply Prod.ext
    · apply Fin.ext
      exact congrArg weight h₁
    · apply Fin.ext
      exact congrArg weight h₂
  have hb (k : Counts m n) (hk : Nonempty {w // counts F G w = k}) :
      Profit (piece (counts F G) k (read m n x a))
        (piece (counts F G) k (read m n y b)) (g k) := by
    by_cases hw : Around (portion F) δ k.1 ∧ Around (portion G) δ k.2
    · have he : g k = d := by simp [g,l,t,hw]
      rw [he]
      exact supply F G T hxy hab hx ha ht hp h k hk (hi _ hw.1) (hj _ hw.2)
    have hz : Profit (piece (counts F G) k (read m n x a))
        (piece (counts F G) k (read m n y b)) 0 :=
      Profit.inst (Profit.zero (((hxy.block_joint m).product (hab.block_joint n)).on_piece _ _))
    apply hz.mono
    apply mul_nonpos_of_nonneg_of_nonpos hd
    rcases not_and_or.mp hw with hh | hh
    · rw [show l k.1 = 1 from ind_true hh]
      linarith [show 0 ≤ t k.2 from ind_nonneg _]
    · rw [show t k.2 = 1 from ind_true hh]
      linarith [show 0 ≤ l k.1 from ind_nonneg _]
  apply (Profit.disclose (g := g) hl (fun k hk ↦ Profit.inst (hb k hk))).mono
  change _ ≤ avg (fun w : Words Ω Γ m n ↦ d * (1 - (l (level F w.1) + t (level G w.2))))
  rw [avg_const_mul,avg_sub (fun _ : Words Ω Γ m n ↦ 1) (fun w ↦ l (level F w.1) + t (level G w.2)),
    avg_const,avg_add (fun w : Words Ω Γ m n ↦ l (level F w.1)) (fun w ↦ t (level G w.2)),avg_prod,
    avg_prod (fun w : Words Ω Γ m n ↦ t (level G w.2))]
  simp only [avg_const]
  apply mul_le_mul_of_nonneg_left _ hd
  change 1-2*δ ≤ 1 - (shortage F m δ + shortage G n δ)
  linarith

private def emptyList (_ : Unit) : Prop := False

private def project (F : Ω → Prop) (T : (I → Prop) → Prop) :
    Subtype (layout F emptyList (fun u (_ : Fin 0 → Prop) ↦ T u)) ≃ Subtype (template F T) where
  toFun w := ⟨w.val.1,w.property⟩
  invFun v := ⟨(v.val,fun _ ↦ ()),v.property⟩
  left_inv w := by exact Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _))
  right_inv _ := rfl

theorem use_one (F : Ω → Prop) (T : (I → Prop) → Prop)
    (hxy : Joint x y) (hx : Local x F) (ht : ∀ u, T u → weight u = r)
    [Nonempty (Subtype (template F T))]
    (h : Profit (branch (template F T) (atIndices I x)) (branch (template F T) (atIndices I y)) d)
    (hi : Room m I r (portion F) δ) (hu : shortage F m δ ≤ δ) (hd : 0 ≤ d) (hδ : 0 ≤ δ) :
    Profit (block m x) (block m y) (d * (1-2*δ)) := by
  let T' : Layout I (Fin 0) := fun u _ ↦ T u
  have ht' (u v) (hv : T' u v) : weight u = r ∧ weight v = 0 :=
    ⟨ht _ hv,by simp [weight_sum]⟩
  have hp : ∃ u v, T' u v := by
    obtain ⟨w,hw⟩ := Classical.arbitrary (Subtype (template F T))
    exact ⟨F ∘ w,fun _ ↦ False,hw⟩
  have hj : Room 0 (Fin 0) 0 (portion emptyList) δ := by
    intro i _
    simp [Fits]
  have hv : shortage emptyList 0 δ ≤ δ := by
    have hh (w : Word Unit 0) : Around (portion emptyList) δ (level emptyList w) := by
      simp [Around,level,weight_sum]
    simpa [shortage,hh] using hδ
  have hh : Profit (branch (layout F emptyList T') (view I (Fin 0) x id))
      (branch (layout F emptyList T') (view I (Fin 0) y id)) d := by
    have : Nonempty (Subtype (layout F emptyList T')) :=
      Nonempty.map (project F T).symm inferInstance
    apply h.relabel (m := project F T)
    all_goals
      intro w z
      simp [branch,view,atIndices,Prod.map,project,Subsingleton.elim w.val.2 z.val.2]
  have hz : Joint (id : Unit → Unit) id := fun _ _ _ ↦ Subsingleton.elim _ _
  let e : Word Ω m ≃ Words Ω Unit m 0 := ⟨fun w ↦ (w,fun _ ↦ ()),Prod.fst,fun _ ↦ rfl,
    fun _ ↦ Prod.ext rfl (Subsingleton.elim _ _)⟩
  apply (use_lists F emptyList T' hxy hz hx (fun _ _ _ ↦ rfl) ht' hp hh hi hj hu hv hd).relabel
    (m := e)
  all_goals intro w z; simp [read,e,Prod.map]

end Lists

end TruthMines.BMC.Corner.Interleave
