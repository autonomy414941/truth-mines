module

public import TruthMines.Results.BlackwellSharp.EntropyCost

/-!
# One ordinary or exceptional row

With the ordinary labels, the left sends one and forces the right to
send one on a selected bin. With the exceptional labels the left sends
zero and forces the right to send one everywhere. At each index the
right's forced action is compatible with every exceptional label and
all ordinary labels for exactly one bin.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner.Sharp

open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel Finset Filter Real
open scoped Classical
open TruthMines.Core.InformationTheory.UniformAverage

variable {R S J T D I U V : Type} [Fintype R] [Fintype S] [Fintype J] [DecidableEq J]
  [Fintype T] [Nonempty T] [Nonempty R]

omit [Nonempty T] [Nonempty R] in
private theorem given_row (e : S → R → Bool) (a : J → T) (s : S) (r : R) :
    surprise (result e) row (a,s,r) = log (mass R) - logCount (e s) r := by
  have hc (g : S → R → Bool) :
      logCount (both (result g) row) (a,s,r) =
      logCount (Prod.map id (Prod.map id (g s))) (a,s,r) := by
    unfold logCount count
    congr 3
    ext ⟨b,t,u⟩
    by_cases h : t = s <;> simp [both,row,result,Prod.map,h,and_comm]
  have hc' : logCount row (a,s,r) =
      logCount (Prod.map id (Prod.map id (fun _ : R ↦ ()))) (a,s,r) := by
    apply congrFun
    apply logCount_equiv
    intro w v
    simp [row,Prod.map]
  have hf : logCount (fun _ : R ↦ ()) r = log (mass R) := by simp [logCount,count,mass]
  rw [surprise,hc,hc']
  simp [logCount_product,hf]

theorem row_info (e : S → R → Bool) :
    avg (surprise (result e (T := T) (J := J)) row) = avg (fun s ↦ H (e s)) := by
  rw [avg_prod]
  simp only [avg_prod (α := S),given_row,avg_sub (fun _ ↦ log (mass R))
    (logCount _),avg_const,H]

abbrev Rows (I U V : Type) := (I × U) ⊕ V

def actions (b : J → I) : Rows I U V → J → Option I
  | .inl (i,_) => fun a ↦ if b a = i then none else some i
  | .inr _ => fun _ ↦ none

def outcome (b : J → I) (j : R → J) (c : I → D → Bool) : Rows I U V → R × D → Bool
  | .inl (i,_) => flipOn (fun r ↦ b (j r) = i) (c i)
  | .inr _ => fun _ ↦ false

def answer (c : I → D → Bool) (r : R × D) : Option I → Bool
  | none => true
  | some i => c i r.2

omit [Fintype R] [Nonempty R] [Fintype J] [DecidableEq J] in
theorem channel (b : J → I) (j : R → J) (c : I → D → Bool) (s : Rows I U V) (w : R × D) :
    (s.isLeft && answer c w (actions b s (forget D j w))) = outcome b j c s w := by
  rcases s with ⟨i,u⟩|v
  · by_cases h : b (j w.1) = i <;> simp [answer,actions,outcome,forget,flipOn,h]
  · rfl

theorem ent_positive {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 ≤ ent a b :=
  add_nonneg (mul_nonneg ha.le (sub_nonneg.mpr (log_le_log ha (le_add_of_nonneg_right hb.le))))
    (mul_nonneg hb.le (sub_nonneg.mpr (log_le_log hb (le_add_of_nonneg_left ha.le))))

def offer (I U V : Type) [Fintype I] [Fintype U] [Fintype V] [Nonempty I]
    [Nonempty U] [Nonempty V] : Ticket where
  forward := ent (mass U) (mass V) / mass (Rows I U V)
  reverse := mass (I × U) * log 2 / mass (Rows I U V)
  hf := div_nonneg (ent_positive (mass_pos _) (mass_pos _)) (mass_pos _).le
  hr := div_nonneg (mul_nonneg (mass_pos _).le (log_nonneg (by norm_num))) (mass_pos _).le

variable [Fintype I] [Fintype U] [Fintype V] [Fintype D]
  [Nonempty I] [Nonempty U] [Nonempty V] [Nonempty D]

theorem forward_info (b : J → I) (j : R → J) (c : I → D → Bool) :
    (offer I U V).forward ≤ avg (surprise
      (result (outcome (U := U) (V := V) b j c) (T := T)) (col (forget D j) (actions b))) := by
  let a (w : SourceKeys T (R × D) J × U) : Stage T (Rows I U V) (R × D) J :=
    (w.1.1,.inl (b (j w.1.2.1),w.2),w.1.2)
  let d (w : SourceKeys T (R × D) J × V) : Stage T (Rows I U V) (R × D) J :=
    (w.1.1,.inr w.2,w.1.2)
  let g (w : SourceKeys T (R × D) J) := (w.2,w.1 (j w.2.1),(none : Option I))
  have hi : Function.Injective a := by
    rintro ⟨⟨t,r⟩,u⟩ ⟨⟨t',r'⟩,u'⟩ e
    simp only [a,Prod.mk.injEq,Sum.inl.injEq] at e
    exact Prod.ext (Prod.ext e.1 e.2.2) e.2.1.2
  have hd : Function.Injective d := by
    rintro ⟨⟨t,r⟩,v⟩ ⟨⟨t',r'⟩,v'⟩ e
    simp only [d,Prod.mk.injEq,Sum.inr.injEq] at e
    exact Prod.ext (Prod.ext e.1 e.2.2) e.2.1
  have hh := info_learn (result (outcome b j c)) (col (forget D j) (actions b)) a d g hi hd
    (by intro w; simp [a,result,outcome,flipOn]) (fun _ ↦ rfl)
    (by intro w; simp [a,col,forget,actions,g]) (fun _ ↦ rfl)
  apply le_of_mul_le_mul_left _ (mass_pos (Stage T (Rows I U V) (R × D) J))
  rw [Fintype.card_mul_expect,show (offer I U V).forward =
    ent (mass U) (mass V) / mass (Rows I U V) from rfl]
  refine Eq.trans_le ?_ hh
  unfold Stage SourceKeys
  rw [mass_prod,mass_prod (Rows I U V),mass_prod (J → T) (R × D)]
  have hp := mass_pos (Rows I U V)
  field_simp

theorem reverse_info (b : J → I) (j : R → J) (c : I → D → Bool)
    (hc : ∀ i, prob (flipOn (fun r ↦ b (j r) = i) (c i)) = 1/2) :
    (offer I U V).reverse ≤ avg (surprise
      (result (outcome (U := U) (V := V) b j c) (T := T) (J := J)) row) := by
  rw [row_info]
  have h₁ (z : I × U) : H (outcome (V := V) b j c (.inl z)) = log 2 := by
    rcases z with ⟨i,u⟩
    rw [H.bool,outcome,hc,one_div,binEntropy_two_inv]
  have h₂ (v : V) : H (outcome (U := U) b j c (.inr v)) = 0 :=
    H.const _ (fun _ _ ↦ rfl)
  change mass (I × U) * log 2 / mass (Rows I U V) ≤ _
  rw [Fintype.expect_eq_sum_div_card,Fintype.sum_sum_type]
  simp only [h₁,h₂,sum_const,mul_zero,card_univ,nsmul_eq_mul,add_zero]
  exact le_rfl

end TruthMines.BMC.Corner.Sharp
