module

public import TruthMines.Results.RationalTwists.Tight
public import TruthMines.Results.RationalTwists.Content
public import TruthMines.Results.RationalTwists.Earlier

/-!
# Removing the finite sieve in a bounded window

The squarefree-quotient test includes primes dividing the prescribed
square factor. Failure at a larger prime forces a large square divisor
of the original form. The other error comes from large common divisors
of the coordinates, which are counted before imposing primitivity.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.BinaryForms
open scoped Classical Topology

noncomputable section

namespace RationalTwists

variable {F : ℤ[X]} (f : Pullback F) {n T y : ℕ} {S : Finset Move} {L X : ℝ} {p : Point}

def witness (n : ℕ) (L X : ℝ) (y : ℕ) (p : Point) :=
  regular f p ∧ ht p ≤ L*X ∧ Exact 2 y (form F n p).natAbs ∧
    |(form F n p : ℝ)| ≤ X^n*(y : ℝ)^2

def retained (n T : ℕ) (L : ℝ) (S : Finset Move) (X : ℝ) (p : Point) :=
  ∃ y ∈ factors T, witness f n L X y p ∧ ¬skipped f n y T L S X p

private def screen (n y G A : ℕ) (L X : ℝ) (p : Point) :=
  0 < p.2 ∧ marked f p ≠ 0 ∧ ht p ≤ L*X ∧ noCommon G p ∧
    form F n p ≠ 0 ∧ y^2 ∣ (form F n p).natAbs ∧ noExtra F n y A p ∧
      |(form F n p : ℝ)| ≤ X^n*(y : ℝ)^2

private def screened (n T G A : ℕ) (L : ℝ) (S : Finset Move) (X : ℝ) (p : Point) :=
  ∃ y ∈ factors T, screen f n y G A L X p ∧ ¬skipped f n y T L S X p

lemma factor_pos {T y : ℕ} (h : y ∈ factors T) : 0 < y := (mem_Icc.mp h).1

private lemma stable_screen (n G A : ℕ) (hy : 0 < y) (L : ℝ) : Stable (screen f n y G A L) := by
  have hp : Stable (fun _ (p : Point) => 0 < p.2) :=
    IsPoly.snd.positive.equiv (fun _ hx p => scaled_pos hx p)
  have hd : Stable (fun _ p => y^2 ∣ (form F n p).natAbs) :=
    Stable.of_congr (pow_pos hy _) (fun _ _ _ _ _ _ h => h.form_dvd F n)
  exact hp.and ((stable_nonzero f.T _).and ((stable_height L).and ((stable_noCommon G).and
    ((stable_nonzero F n).and (hd.and ((stable_noExtra F n hy A).and
      (stable_form_size F n y)))))))

private lemma screen_density (n T G A : ℕ) (hl : 1 ≤ L) (S : Finset Move) :
    HasDensity (fun X => #(selected L (screened f n T G A L S) X)) := by
  have h : Stable (screened f n T G A L S) := Stable.any
    (fun y hy => (stable_screen f n G A (factor_pos hy) L).and (stable_skipped f n y T L S).not)
  apply h.density hl
  rintro X _ p ⟨_,_,hp,_⟩
  exact hp.2.2.1

private lemma screen_includes (G A : ℕ) (h : retained f n T L S X p) :
    screened f n T G A L S X p := by
  obtain ⟨y,hy,⟨hr,hh,he,hb⟩,hk⟩ := h
  exact ⟨y,hy,⟨hr.1.1,hr.2,hh,prim_noCommon hr.1 _,Int.natAbs_ne_zero.mp he.1,he.2.1,
    exact_noExtra (factor_pos hy) he _,hb⟩,hk⟩

private lemma false_positive {G A : ℕ} (h : screened f n T G A L S X p)
    (h' : ¬retained f n T L S X p) :
    (0 < p.2 ∧ ht p ≤ L*X ∧ noCommon G p ∧ ¬prim p) ∨ largeDivisor f n A (L*X) p := by
  obtain ⟨y,hy,⟨hp,hm,hh,hc,hne,hd,hx,hb⟩,hk⟩ := h
  by_cases hr : prim p
  · have hn : ¬Exact 2 y (form F n p).natAbs := fun he =>
      h' ⟨y,hy,⟨⟨hr,hm⟩,hh,he,hb⟩,hk⟩
    have hex : ¬∀ l : Nat.Primes, ¬(y*l.val)^2 ∣ (form F n p).natAbs :=
      fun h₀ => hn ⟨Int.natAbs_ne_zero.mpr hne,hd,h₀⟩
    push Not at hex
    obtain ⟨l,hl⟩ := hex
    have h₀ : A ≤ l.val := le_of_not_ge (fun he => hx ⟨l.val,mem_Icc.mpr
      ⟨l.property.two_le,he⟩,hl⟩)
    exact Or.inr ⟨⟨hr,hm⟩,hh,y*l.val,h₀.trans (Nat.le_mul_of_pos_left _ (factor_pos hy)),hl⟩
  exact Or.inl ⟨hp,hh,hc,hr⟩

theorem retained_density (hf : Simple F) (hn : F.natDegree ≤ n) (hu : n ≤ F.natDegree+1)
    (h6 : 6 ≤ n) (hl : 1 ≤ L) (T : ℕ) (S : Finset Move) :
    HasDensity (fun X => #(selected L (retained f n T L S) X)) := by
  apply HasDensity.approx
  intro ε he
  obtain ⟨G,hG⟩ := exists_nat_gt (9*L^2/(ε/2))
  have hg : 0 < (G:ℝ) := lt_of_le_of_lt (by positivity) hG
  obtain ⟨A,_,ha⟩ := divisor_tail f hf hn hu h6 (L := L) (half_pos he)
  refine ⟨_,screen_density f n T G A hl S,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),ha] with X hx h
  let s := selected L (retained f n T L S) X
  let t := selected L (screened f n T G A L S) X
  have hs : s ⊆ t := fun p hp => mem_filter.mpr
    ⟨(mem_filter.mp hp).1,screen_includes f G A (mem_filter.mp hp).2⟩
  have hc := common_bound (Nat.cast_pos.mp hg) (one_le_mul_of_one_le_of_one_le hl hx)
  have h₀ : 9*(L*X)^2*(1/G) ≤ ε/2*X^2 := by
    have hh := (div_lt_iff₀ (half_pos he)).mp hG
    field_simp
    linarith
  have hh : (#t:ℝ) ≤ #s + (9*(L*X)^2*(1/G) + ε/2*X^2) := by
    apply compare_count (hc.or h)
    intro p hp hp'
    exact false_positive f (mem_filter.mp hp).2 (fun he' =>
      hp' (mem_filter.mpr ⟨(mem_filter.mp hp).1,he'⟩))
  change |(#s:ℝ) - #t| ≤ ε*X^2
  rw [abs_le]
  have hi : (#s:ℝ) ≤ #t := Nat.cast_le.mpr (card_le_card hs)
  constructor <;> linarith [show 0 ≤ ε*X^2 by positivity]

end RationalTwists
