module

public import TruthMines.Results.RoundAverage.Comparison
public import TruthMines.Results.RoundAverage.Bridge

/-!
# Separation for candidates that share a starting segment
-/

@[expose] public section

namespace TruthMines.Results.RoundAverage

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real AverageTrace CircularTrace
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests
open scoped ComplexConjugate

variable {x y w u U V : Bits} {p : Parameter} {i j k l m n N R M r s d : ℕ}
variable {a b c t δ ε E H B L K A S X Y : ℝ} {z v q α β γ : ℂ}
variable {P Q : Experiment Bits} {f g : Test} {σ τ : Sym}

open scoped Classical

variable (q₀ : Scale p)

def lateTest (n : ℕ) (δ : ℝ) (U V w : Bits) : Test :=
  if h : ∃ f, distinguishes q₀ n δ U V w f then h.choose else fun _ => 0

def lateTests (n : ℕ) (δ : ℝ) : Finset Test :=
  (words 2 q₀.D ×ˢ words 2 (q₀.D+q₀.B) ×ˢ words 2 (q₀.D+q₀.B)).image
    (fun v => lateTest q₀ n δ v.1 v.2.1 v.2.2)

lemma late_bounded (h : f ∈ lateTests q₀ n δ) : bounded f := by
  obtain ⟨v,_,rfl⟩ := mem_image.mp h
  unfold lateTest
  split
  next he => exact he.choose_spec.1
  simp [bounded]

lemma late_card (n : ℕ) (δ : ℝ) : (lateTests q₀ n δ).card ≤
    2^q₀.D * (2^(q₀.D+q₀.B) * 2^(q₀.D+q₀.B)) := by
  refine card_image_le.trans ?_
  simp only [card_product,card_words,le_refl]

lemma position (hx : x.length = n) (hy : y.length = n)
    (hs : shared R x y) (hne : ¬ List.IsRotated x y) :
    ∃ a b, List.IsRotated x a ∧ List.IsRotated y b ∧ splitAt a b R := by
  obtain ⟨a,b,ha,hb,he⟩ := hs
  have ha' := ha.perm.length_eq.symm.trans hx
  have hb' := hb.perm.length_eq.symm.trans hy
  have hd : a ≠ b := fun h => hne (ha.trans (h ▸ hb.symm))
  obtain ⟨d,hd',hd''⟩ := split_exists ha' hb' hd
  have hr : R ≤ d := by
    by_contra! h
    have hh := congrArg (List.take (d+1)) he
    rw [List.take_take,List.take_take,Nat.min_eq_left h] at hh
    exact hd''.2 hh
  exact ⟨_,_,ha.trans ⟨d-R,rfl⟩,hb.trans ⟨d-R,rfl⟩,
    split_shift hd'' (by omega) (by omega) hr⟩

lemma agree.rotate {T : Finset Test} (h : agree p δ T x y)
    (hx : 0 < x.length) (hy : 0 < y.length) (ha : List.IsRotated x U) (hb : List.IsRotated y V) :
    agree p δ T U V := by
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨j,rfl⟩ := hb
  intro f hf
  rw [random_rotate p hx,random_rotate p hy]
  exact h _ hf

namespace Setup

variable {q₀ : Scale p} (h : Setup q₀ n E δ)
include h

lemma late_pair (hx : x.length = n) (hy : y.length = n)
    (hx' : reliable q₀.b q₀.k δ x) (hy' : reliable q₀.b q₀.k δ y)
    (ht : agree p δ (lateTests q₀ n δ) x y) (hs : splitAt x y (2*q₀.D)) : False := by
  let U := x.take q₀.D
  let V := slice q₀.D (q₀.D+q₀.B) x
  let W := slice q₀.D (q₀.D+q₀.B) y
  have hL : 2*q₀.D + q₀.B ≤ n := h.length
  have hu : U.length = q₀.D := List.length_take_of_le (by omega)
  have hv : V.length = q₀.D+q₀.B := by
    simp only [V,slice,List.length_take,List.length_drop]; omega
  have hw : W.length = q₀.D+q₀.B := by
    simp only [W,slice,List.length_take,List.length_drop]; omega
  have hb := q₀.room
  have hd := hs.block (j := q₀.D) (n := q₀.D+q₀.B) (by omega) (by omega)
  rw [show 2*q₀.D-q₀.D = q₀.D by omega] at hd
  have h₁ : U++V <+: x := by
    rw [show U++V = x.take (q₀.D+(q₀.D+q₀.B)) by exact List.take_add.symm]
    exact List.take_prefix _ _
  have h₂ : U++W <+: y := by
    have hh : U = y.take q₀.D := hs.common (by omega)
    rw [hh,show y.take q₀.D++W = y.take (q₀.D+(q₀.D+q₀.B)) by exact List.take_add.symm]
    exact List.take_prefix _ _
  have he := h.comparison hu hv hw hd
  have hh : distinguishes q₀ n δ U V W (lateTest q₀ n δ U V W) := by
    rw [lateTest,dite_eq_left he]
    exact he.choose_spec
  exact (hh.2 _ _ hx hy hx' hy' h₁ h₂).not_ge
    (ht _ (mem_image.mpr ⟨(U,V,W),by simp [hu,hv,hw],rfl⟩))

lemma close (hx : x.length = n) (hy : y.length = n)
    (hx' : reliable q₀.b q₀.k δ x) (hy' : reliable q₀.b q₀.k δ y)
    (ht : agree p δ (lateTests q₀ n δ) x y) (hs : shared (2*q₀.D) x y) :
    List.IsRotated x y := by
  by_contra hn
  obtain ⟨a,b,ha,hb,he⟩ := position hx hy hs hn
  exact h.late_pair (ha.perm.length_eq.symm.trans hx) (hb.perm.length_eq.symm.trans hy)
    (reliable.rotate _ hx' ha) (reliable.rotate _ hy' hb)
    (ht.rotate (by rw [hx]; exact h.pos) (by rw [hy]; exact h.pos) ha hb) he

end Setup

end

end TruthMines.Results.RoundAverage
