module

public import TruthMines.Results.BlackwellSharp.Arrange

/-!
# Rates obtained from the extra queries

Each opening silence contributes β extra queries, even though their
number varies across branches. Use x for the ratio of exceptional
labels to ordinary labels in a single bin. For a fixed slot alphabet
the opening probability must be sufficiently small, uniformly in x.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner.Sharp

open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel.Corner Finset Filter Real
open scoped Classical

open Pairs Shares
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

def front (q x : ℝ) := q * ent 1 x / (1 + q*x)

def backRate (q x : ℝ) := log 2 / (1 + q*x)

def send (q β p x : ℝ) := binEntropy p / 2 + p*β*front q x

def receive (q β p x : ℝ) := (1-p)*log 2 + p*β*backRate q x

def Scheme (q β d : ℝ) :=
  ∀ (I J : Type) [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (P : Point) (A U : Type) [Fintype A] [Fintype U] [Nonempty A] [Nonempty U],
    d * (mass A / (mass A + mass U)) < 1 →
    let t := 2 * mass A / (2 * mass A + mass U) * β
    Gain P (Pairs.first (A := A) (U := U)) Pairs.second t
      (t * front q (mass J/mass I)) (t * backRate q (mass J/mass I))

variable {q β d : ℝ} {k n : ℕ}

private theorem normalize {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ent 1 (b/a) = ent a b / a := by
  have hc := add_pos ha hb
  have he : 1 + b/a = (a+b)/a := by field_simp
  rw [ent,he,log_div hc.ne' ha.ne',log_div hb.ne' ha.ne',log_one,ent]
  field_simp
  ring

private theorem assemble (I D : Type) [Fintype I] [Nonempty I]
    [AddCommGroup D] [Fintype D] [DecidableEq D] (he : q = 1/mass I) (hb : 0 ≤ β)
    (seed : ∀ (V W : Type) [Fintype V] [Fintype W] [Nonempty V] [Nonempty W] (P : Point),
      Use (offer I V W) P (Prod.fst : D × Bool → _) Slots.observe β) :
    ∃ d : ℝ, 0 < d ∧ Scheme q β d := by
  have hd := mass_pos D
  refine ⟨4*mass D,by positivity,?_⟩
  intro V W _ _ _ _ P A U _ _ _ _ h
  have ha := mass_pos A
  have hu := mass_pos U
  have hf : 2 * mass D * (2 * mass A / (2 * mass A + mass U)) < 1 := by
    rw [← mul_div_assoc,div_lt_one (by positivity)]
    rw [← mul_div_assoc,div_lt_one (by positivity)] at h
    linarith
  have hg := Slots.combine hb (seed V W P) hf
  have hv := mass_pos V
  have hw := mass_pos W
  have hi := mass_pos I
  have he₁ : front q (mass W/mass V) = (offer I V W).forward := by
    rw [front,normalize hv hw,he]
    simp only [offer,Rows,mass_sum,mass_prod]
    field_simp
  have he₂ : backRate q (mass W/mass V) = (offer I V W).reverse := by
    rw [backRate,he]
    simp only [offer,Rows,mass_sum,mass_prod]
    field_simp
  rw [he₁,he₂]
  exact hg

theorem make_scheme (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    (he : q = 1/mass I) (hl : q ≤ 1/8) (hk : 0 < k)
    (hn : k*log 2 ≤ offset q n) (hb : 0 ≤ β)
    (hb' : charge q * (k*β) ≤ k*log 2 - log (k+1) - offset q 0) :
    ∃ d : ℝ, 0 < d ∧ Scheme q β d := by
  apply assemble I (Label (Word (Mask I) n) k) he hb
  intro V W _ _ _ _ P
  exact Slots.from_draw hk (draw_gain he hl hn hb hb')

theorem Scheme.finite (h : Scheme q β d) (hq : 0 < q) (hb : 0 ≤ β)
    (A U V W : Type) [Fintype A] [Fintype U] [Fintype V] [Fintype W]
    [Nonempty A] [Nonempty U] [Nonempty V] [Nonempty W]
    (hf : d * (mass A / (mass A + mass U)) < 1) :
    let p := mass A / (mass A + mass U)
    let x := mass W / mass V
    Rates (send q β p x) (receive q β p x) (1+p*β) := by
  let p := mass A / (mass A + mass U)
  let x := mass W / mass V
  have ha := mass_pos A
  have hu := mass_pos U
  have hp : 0 < p := by unfold p; positivity
  have hp' : p < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hx : 0 < x := div_pos (mass_pos W) (mass_pos V)
  have ht : 0 ≤ front q x := div_nonneg
    (mul_nonneg hq.le (ent_positive one_pos hx)) (by positivity)
  have hr : 0 < send q β p x := add_pos_of_pos_of_nonneg (half_pos (binEntropy_pos hp hp'))
    (by positivity)
  have hs : 0 < receive q β p x := add_pos_of_pos_of_nonneg (mul_pos (by linarith) ln2_pos)
    (by unfold backRate; have := ln2_pos; positivity)
  apply realize (X := A ⊕ U) (Y := Bool) (by change 0 < 1+p*β; positivity) hr hs
  intro P
  obtain ⟨e,he,hg⟩ := zeroEquiv (A := A) (U := U)
  have : Nonempty {w : Root A U // opening w = false} := Nonempty.map e inferInstance
  have j := (h V W P A U hf).relabel he.symm hg.symm
  have g := ask_keep (show Joint (Prod.fst : Root A U → _) Prod.snd from fun _ _ he ↦ he)
    opening Sum.isRight id (fun _ ↦ rfl) false j
  rw [zero_fraction] at g
  have hstep : (2 * mass A + mass U) / (2 * (mass A + mass U)) *
      (2 * mass A / (2 * mass A + mass U) * β) = p*β := by unfold p; field_simp
  simp only [← mul_assoc] at g hstep
  rw [hstep] at g
  apply g.mono le_rfl
  · have hh := opening_forward (A := A) (U := U)
    rw [scale_entropy ha hu] at hh
    exact add_le_add_left hh _
  · have hh := opening_reverse (A := A) (U := U)
    rw [show mass U * log 2 / (mass A+mass U) = (1-p)*log 2 by
      unfold p; field_simp; ring] at hh
    exact add_le_add_left hh _

end TruthMines.BMC.Corner.Sharp
