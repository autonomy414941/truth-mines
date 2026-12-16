import TruthMines.OrbitReset.Means
import TruthMines.SubcubicSynchronization.Rigidity
import TruthMines.TripleRendezvous.Plateau

/-!
# Transporting mass across orbits

Exact equations on small preimages survive a push by one letter
followed by averaging on each orbit, at the cost of shrinking the
size and time budgets. The word length paid for averaging is only
the dimension of the space of measures, by stabilization of the
span of variations.

Repeatedly adding a transported solution makes every occupied color
positive in at most as many steps as there are colors.
-/

open Finset TruthMines.CernyCubicResetBound TruthMines.TransitiveReset
open TruthMines.SubcubicSynchronization TruthMines.TripleRendezvous

namespace TruthMines.OrbitReset

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
    {r b d T : ℕ} {o : Q → Fin r} {F : Finset Q} {z : ℚ} {h : Fin r → ℚ}

def BoundedFibers (A : Automaton Q α) (d : ℕ) : Prop :=
  ∀ (a : α) (y : Q), #(A.preimage {y} [a]) ≤ d

lemma BoundedFibers.expand (hd : BoundedFibers A d) (a : α) (I : Finset Q) :
    #(A.preimage I [a]) ≤ d*#I := by
  have he : A.preimage I [a] = I.biUnion fun y => A.preimage {y} [a] := by ext; simp
  rw [he]
  refine card_biUnion_le.trans ((sum_le_sum (fun y _ => hd a y)).trans ?_)
  rw [sum_const,smul_eq_mul,mul_comm]

lemma pull_push (A : Automaton Q α) (p : Q → ℚ) (w : List α) (F : Finset Q) :
    ∑ y ∈ F, A.pushMap w p y = ∑ x ∈ A.preimage F w, p x := by
  simp only [Automaton.pushMap,LinearMap.coe_mk,AddHom.coe_mk,Automaton.preimage,sum_filter]
  rw [sum_comm]
  simp

lemma empty_pull (A : Automaton Q α) (I : Finset Q) : A.preimage I [] = I := by
  ext; simp

lemma all_words (A : Automaton Q α) (p : Q → ℚ) (I : Finset Q)
    (ht : ∀ w, w.length ≤ Fintype.card Q → ∑ x ∈ A.preimage I w, p x = z)
    (w : List α) : ∑ x ∈ A.preimage I w, p x = z := by
  have base : ∑ x ∈ I, p x = z := by simpa only [empty_pull] using ht [] (Nat.zero_le _)
  have hall (u : Q → ℚ) (hu : u ∈ Submodule.span ℚ
      {u | ∃ v : List α, v.length ≤ Fintype.card Q ∧ u = A.pushMap v p - p}) :
      ∑ y ∈ I, u y = 0 := by
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨v,hv,rfl⟩ := hu
      simp only [Pi.sub_apply,sum_sub_distrib,pull_push,ht v hv,base,sub_self]
    | zero => simp
    | add u u' _ _ hu hu' => simp [sum_add_distrib,hu,hu']
    | smul a u _ hu => simp [← mul_sum,hu]
  simpa only [Pi.sub_apply,sum_sub_distrib,pull_push,base,sub_eq_zero] using
    hall _ (mem_short_variations A p w)

private lemma inverse (A : Automaton Q α) (I : Finset Q) (w : List (Letter A)) :
    (forward A).preimage I w = (backward A).image I w.reverse := by
  have he : (forward A).preimage I w = A.preimage I (w.map Subtype.val) := by
    ext; simp only [Automaton.mem_preimage,forward_eval]
  rw [he]
  simpa only [empty_pull,List.reverse_reverse,List.append_nil] using pullback A I w.reverse []

private lemma averaged (ho : Classifies (forward A) o) (p : Q → ℚ) (I : Finset Q)
    (ht : ∀ w, w.length ≤ Fintype.card Q → ∑ x ∈ (backward A).image I w, p x = z) :
    ∑ x ∈ I, mean o p (o x) = z := by
  have hh (w : List (Letter A)) (hw : w.length ≤ Fintype.card Q) :
      ∑ x ∈ (forward A).preimage I w, p x = z := by
    rw [inverse]
    exact ht _ (by simpa)
  have he (V) (hv : V ∈ orbit (backward A) I) : ∑ x ∈ V, p x = z := by
    obtain ⟨w,rfl⟩ := mem_orbit.mp hv
    simpa only [inverse,List.reverse_reverse] using all_words (forward A) p I hh w.reverse
  have hn : (0:ℚ) < #(orbit (backward A) I) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨_,initial _ _⟩)
  apply mul_left_cancel₀ hn.ne'
  rw [← orbit_sum (backward_perm A) (backwards ho),sum_congr rfl he,sum_const,nsmul_eq_mul]

def Tests (A : Automaton Q α) (F : Finset Q) (o : Q → Fin r)
    (h : Fin r → ℚ) (z : ℚ) (T b : ℕ) : Prop :=
  ∀ v, v.length ≤ T → #(A.preimage F v) ≤ b → ∑ x ∈ A.preimage F v, h (o x) = z

private lemma Tests.transport (ho : Classifies (forward A) o) (hd : BoundedFibers A d)
    (ht : Tests A F o h z (T + (Fintype.card Q+1)) (d*b)) (a : α) :
    Tests A F o (mean o (A.pushMap [a] (fun x => h (o x)))) z T b := by
  intro v hv hb
  apply averaged ho
  intro w hw
  rw [pull_push,← pullback]
  let u := w.reverse.map Subtype.val ++ v
  have hu : #(A.preimage F u) ≤ b := by
    unfold u
    rw [pullback,(backward_perm A).card]
    exact hb
  have he : A.preimage (A.preimage F u) [a] = A.preimage F (a::u) := by ext; simp
  have hh := (hd.expand a _).trans (Nat.mul_le_mul_left d hu)
  rw [he] at hh
  rw [he]
  apply ht _ _ hh
  simp only [u,List.length_cons,List.length_append,List.length_reverse,List.length_map]
  omega


omit [Fintype Q] [DecidableEq Q] in
private lemma exit_edge (hc : A.IsStronglyConnected)
    (hx : ∃ x, 0 < h (o x)) (hy : ¬ ∀ y, 0 < h (o y)) :
    ∃ (x : Q) (a : α), 0 < h (o x) ∧ ¬ 0 < h (o (A.step x a)) := by
  by_contra! hstep
  obtain ⟨x,hx⟩ := hx
  apply hy
  intro y
  obtain ⟨w,rfl⟩ := hc x y
  induction w generalizing x with
  | nil => exact hx
  | cons a w ih => exact ih _ (hstep x a hx)

private def missing (h : Fin r → ℚ) := univ.filter (fun i => ¬ 0 < h i)

private lemma Tests.positive_aux (ho : Classifies (forward A) o) (hc : A.IsStronglyConnected)
    (hd : BoundedFibers A d) (hd' : 0 < d) (hF : #F ≤ b) {j : ℕ}
    (ht : Tests A F o h z (T + j*(Fintype.card Q+1)) (d^j*b))
    (hz : 0 < z) (hh : ∀ i, 0 ≤ h i) (hm : #(missing h) ≤ j) :
    ∃ (g : Fin r → ℚ) (w : ℚ), 0 < w ∧ (∀ i, 0 ≤ g i) ∧
      (∀ x, 0 < g (o x)) ∧ Tests A F o g w T b := by
  induction j generalizing h z with
  | zero =>
    refine ⟨h,z,hz,hh,?_,by simpa using ht⟩
    intro x
    by_contra he
    have hu : o x ∈ missing h := mem_filter.mpr ⟨mem_univ _,he⟩
    exact (card_pos.mpr ⟨_,hu⟩).not_ge hm
  | succ j ih =>
    rw [Nat.succ_mul,← add_assoc,pow_succ',mul_assoc] at ht
    have hb : b ≤ d^j*b := Nat.le_mul_of_pos_left _ (pow_pos hd' _)
    have hd'' : d^j*b ≤ d*(d^j*b) := Nat.le_mul_of_pos_left _ hd'
    have hkeep : Tests A F o h z (T + j*(Fintype.card Q+1)) (d^j*b) :=
      fun v hv hu => ht v (hv.trans (Nat.le_add_right ..)) (hu.trans hd'')
    by_cases hp : ∀ x, 0 < h (o x)
    · exact ⟨h,z,hz,hh,hp,fun v hv hu =>
        hkeep v (hv.trans (Nat.le_add_right ..)) (hu.trans hb)⟩
    have hx : ∃ x, 0 < h (o x) := by
      by_contra! hn
      have he := hkeep [] (Nat.zero_le _) (by rw [empty_pull]; exact hF.trans hb)
      exact hz.not_ge (he ▸ (sum_nonpos (fun x _ => hn x)))
    obtain ⟨x,a,hx,he⟩ := exit_edge hc hx hp
    let p := A.pushMap [a] (fun y => h (o y))
    have hn (y) : 0 ≤ p y := sum_nonneg (fun _ _ => hh _)
    let g (i) := h i + mean o p i
    have hl (i) : h i ≤ g i := le_add_of_nonneg_right (mean_nonneg hn o i)
    have hs : missing g ⊂ missing h := by
      refine ⟨fun i hi => mem_filter.mpr ⟨mem_univ _,fun hi' =>
        (mem_filter.mp hi).2 (hi'.trans_le (hl _))⟩,?_⟩
      intro hsub
      have hpos : 0 < p (A.step x a) := by
        apply hx.trans_le
        apply single_le_sum (f := fun y => h (o y)) (fun _ _ => hh _)
        exact mem_filter.mpr ⟨mem_univ _,rfl⟩
      exact (mem_filter.mp (hsub (mem_filter.mpr ⟨mem_univ _,he⟩))).2
        (add_pos_of_nonneg_of_pos (hh _) (mean_pos hn hpos o))
    refine ih (h := g) (z := z+z) ?_ (add_pos hz hz) (fun i => (hh i).trans (hl i))
      (Nat.le_of_lt_succ ((card_lt_card hs).trans_le hm))
    intro v hv hu
    simp only [g,sum_add_distrib,hkeep v hv hu]
    exact congrArg (z + ·) (ht.transport ho hd a v hv hu)

lemma Tests.positive (ho : Classifies (forward A) o) (hc : A.IsStronglyConnected)
    (hd : BoundedFibers A d) (hd' : 0 < d) (hF : #F ≤ b)
    (ht : Tests A F o h z (T + r*(Fintype.card Q+1)) (d^r*b))
    (hz : 0 < z) (hh : ∀ i, 0 ≤ h i) :
    ∃ (g : Fin r → ℚ) (w : ℚ), 0 < w ∧ (∀ i, 0 ≤ g i) ∧
      (∀ x, 0 < g (o x)) ∧ Tests A F o g w T b :=
  ht.positive_aux ho hc hd hd' hF hz hh (by simpa using card_le_univ (missing h))

end TruthMines.OrbitReset
