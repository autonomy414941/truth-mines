module

public import TruthMines.Results.OrbitReset.Grouping
public import TruthMines.Results.OrbitReset.Means
public import TruthMines.Results.SubcubicSynchronization.Means

/-!
# Approximating an additive cost by short permutation words

Use the elimination bound on unions of parts. We retain one mean
per orbit of points. Only the size of the test set, cost bound
and desired time saving enter the cutoff.
-/

@[expose] public section

open Finset TruthMines.Core.Automata TruthMines.Results.TransitiveReset TruthMines.Core.Automata.PermutationWords

namespace TruthMines.Results.OrbitReset

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {P : Automaton Q α}
    {r b C q M L : ℕ} {o : Q → Fin r} {F : Finset Q} {t s : Finset (Finset Q)}
    {f : Q → ℚ}

private def entry (t : Finset (Finset Q)) (f : Q → ℚ) : Table Q :=
  fun I V => if I ∈ t then ∑ x ∈ V, f x else 0

private def allowanceFor (o : Q → Fin r) (t : Finset (Finset Q)) (f : Q → ℚ)
    (I : Finset Q) := if I ∈ t then ∑ x ∈ I, mean o f (o x) else 0

private lemma sum_at (H : Groups P F t s M L) (g : Q → ℚ) :
    (∑ I ∈ s, if I ∈ t then ∑ x ∈ I, g x else 0) = ∑ x ∈ F, g x := by
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr H.sub,← H.cover]
  exact (sum_biUnion (f := g) H.disjoint).symm

private lemma total_at (H : Groups P F t s M L) (G : Permutes P)
    (f : Q → ℚ) (w : List α) :
    total P s (entry t f) w = ∑ x ∈ P.image F w, f x := by
  simp only [total,entry,Automaton.image,sum_image (G w).injOn]
  exact sum_at H (fun x => f (P.eval x w))

private lemma start (H : Groups P F t s M L) (G : Permutes P) (ho : Classifies P o)
    (hF : #F ≤ b) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ C) :
    Costs P s (entry t f) (allowanceFor o t f) (C*b) (M*(C*b)) L := by
  have hb (I) (hi : I ∈ s) (V) (hv : V ∈ orbit P I) :
      0 ≤ entry t f I V ∧ entry t f I V ≤ (↑(C*b:ℕ):ℚ) := by
    have hh := (G.size hv).le.trans ((card_le_card (mem_powerset.mp (H.within hi))).trans hF)
    unfold entry
    split
    · refine ⟨sum_nonneg fun x _ => (hf x).1,?_⟩
      have hw := sum_le_card_nsmul V f C (fun x _ => (hf x).2)
      rw [nsmul_eq_mul,mul_comm] at hw
      exact hw.trans (by exact_mod_cast Nat.mul_le_mul_left C hh)
    exact ⟨le_rfl,by positivity⟩
  refine ⟨hb,?_,?_⟩
  · intro I hi
    by_cases hI : I ∈ t
    · have h := sum_le_card_nsmul (orbit P I) (entry t f I) (↑(C*b:ℕ):ℚ)
        (fun V hv => (hb I hi V hv).2)
      rw [nsmul_eq_mul] at h
      exact h.trans (by exact_mod_cast Nat.mul_le_mul_right (C*b) (H.small I hI))
    simp [entry,hI]
    positivity
  intro I _ _
  by_cases hI : I ∈ t
  · simpa only [entry,allowanceFor,ite_eq_left hI] using (orbit_sum G ho I f).le
  simp [entry,allowanceFor,hI]

lemma average_lower (G : Permutes P) (ho : Classifies P o)
    (hq : 0 < q) (hb : 0 < b) (hC : 0 < C) (hn : cut b C q ≤ Fintype.card Q)
    (hF : #F ≤ b) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ C)
    {z : ℚ} (hl : ∀ w, q*w.length ≤ Fintype.card Q^2 → z ≤ ∑ x ∈ P.image F w, f x) :
    z ≤ (∑ x ∈ F, mean o f (o x)) + ((2:ℚ)^b)^2 := by
  let n := Fintype.card Q
  let K := 2^b
  let D := saving b q
  let B := C*b
  have hk : 0 < K := by unfold K; positivity
  have hd : 0 < D := by unfold D saving; positivity
  have hp : 2^#F ≤ K := Nat.pow_le_pow_right (by decide) hF
  have hB : 0 < B := Nat.mul_pos hC hb
  obtain ⟨a,ha,ha',hgap⟩ := gap P F b K B D hp
  obtain ⟨t,s,H⟩ := group_labels P F (Nat.le_mul_of_pos_right _ ha) hgap
  have hu : finalSize K B D (B*a) K ≤ step b K B D a := Nat.le_add_left _ _
  have hw : D*finalSize K B D (B*a) K ≤ n :=
    (Nat.mul_le_mul_left _ (hu.trans ha')).trans hn
  have hs : #s ≤ K := (card_le_card H.within).trans ((card_powerset F).le.trans hp)
  have he := start H G ho hF hf
  rw [show (Fintype.card Q*a)*(C*b) = n*(B*a) from by change (n*a)*B = _; ring] at he
  have ht : q*(K*window n D) ≤ n^2 := by
    have hh : window n D * (3*K*q) ≤ 3*n^2 := Nat.div_mul_le_self (3*n^2) D
    linarith only [hh]
  have hw' : Floor P s (entry t f) (K*window n D) z := by
    intro w hw'
    rw [total_at H G]
    exact hl w ((Nat.mul_le_mul_left _ hw').trans ht)
  have hz : z ≤ B := by
    have hh := hl [] (by simp)
    rw [Automaton.image_nil] at hh
    have ha := sum_le_card_nsmul F f C (fun x _ => (hf x).2)
    rw [nsmul_eq_mul,mul_comm] at ha
    exact (hh.trans ha).trans (by exact_mod_cast Nat.mul_le_mul_left C hF)
  have hc (I) : 0 ≤ allowanceFor o t f I := by
    unfold allowanceFor
    split
    · exact sum_nonneg fun x _ => mean_nonneg (fun y => (hf y).1) o _
    exact le_rfl
  have h := floor_le G hk hB hd (Nat.mul_pos hB ha) hw (Nat.mul_le_mul_left n hu)
    hs le_rfl he H.family hc hz hw'
  have hsum : ∑ I ∈ s, allowanceFor o t f I = ∑ x ∈ F, mean o f (o x) :=
    sum_at H (fun x => mean o f (o x))
  rw [hsum] at h
  refine h.trans (add_le_add le_rfl ?_)
  have : (#s:ℚ)*K ≤ (K:ℚ)^2 := by rw [sq]; gcongr
  simpa only [K,Nat.cast_pow,Nat.cast_ofNat] using this

lemma average_upper (G : Permutes P) (ho : Classifies P o)
    (hq : 0 < q) (hb : 0 < b) (hC : 0 < C) (hn : cut b C q ≤ Fintype.card Q)
    (hF : #F ≤ b) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ C)
    {z : ℚ} (hl : ∀ w, q*w.length ≤ Fintype.card Q^2 → (∑ x ∈ P.image F w, f x) ≤ z) :
    (∑ x ∈ F, mean o f (o x)) ≤ z + ((2:ℚ)^b)^2 := by
  let g (x) := (C:ℚ) - f x
  have hg (x) : 0 ≤ g x ∧ g x ≤ C :=
    ⟨sub_nonneg.mpr (hf x).2,sub_le_self _ (hf x).1⟩
  have h := average_lower G ho hq hb hC hn hF hg (z := #F*C-z) (by
    intro w hw
    simp only [g,sum_sub_distrib,sum_const,nsmul_eq_mul,G.card]
    exact sub_le_sub le_rfl (hl w hw))
  have hm (x) : mean o g (o x) = (C:ℚ) - mean o f (o x) := by
    have hp : (#(shade o (o x)):ℚ) ≠ 0 :=
      (Nat.cast_pos.mpr (card_pos.mpr ⟨x,mem_shade.mpr rfl⟩)).ne'
    rw [mean,mean]
    simp only [g,sum_sub_distrib,sum_const,nsmul_eq_mul,sub_div,mul_div_cancel_left₀ _ hp]
  simp only [hm,sum_sub_distrib,sum_const,nsmul_eq_mul] at h
  linarith only [h]

end TruthMines.Results.OrbitReset
