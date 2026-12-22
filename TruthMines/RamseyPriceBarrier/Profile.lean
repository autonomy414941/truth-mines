module

public import TruthMines.RamseyPriceBarrier.Prices
public import TruthMines.DiagonalRamsey.Fixed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relating the barrier to the profile criterion

We use the orientation in Grenfell, *Pooling prices in the diagonal
Ramsey descent*, v3, pp. 2–3. The second forbidden order has fraction
l and the first colour has degree fraction d. In an `Offer` the first
order has fraction x. The price test is specified explicitly.
-/

@[expose] public section

open Real Set TruthMines.DiagonalRamsey.Cert

namespace TruthMines.RamseyPriceBarrier

def SymmetricProfile (F : ℝ → ℝ) : Prop := ∀ y ∈ Icc (0 : ℝ) 1, F (1-y) = F y

/-- Fitting thresholds, two supporting lines, strict budget and
either the neutral-law test or the one-column formulas. -/
def Plan (F : ℝ → ℝ) (l d : ℝ) : Prop :=
  ∃ w u p q a b c e : ℝ, 0 < w ∧ 0 ≤ u ∧ p ∈ Ioo (0 : ℝ) 1 ∧ q ∈ Ioo (0 : ℝ) 1 ∧
    p < d ∧ (0 < u → q < 1-d) ∧
    (∀ y ∈ Icc (0 : ℝ) 1, F y ≤ a*y + b*(1-y)) ∧
    (∀ y ∈ Icc (0 : ℝ) 1, u*F y ≤ c*y + e*(1-y)) ∧
    (1-l)*(a+e)+l*(b+c) < (1+w+u)*F l ∧
    (LawTest w u a c p q d ∨ (u = 0 ∧ OneTest w a c p))

/-- The gate uses a slope m no larger than the left derivative M.
Thus taking the smaller of the two slopes at a knot is allowed.
No mesh size is specified. -/
def ProfileCriterion (F : ℝ → ℝ) : Prop :=
  ContinuousOn F (Icc 0 1) ∧ SymmetricProfile F ∧
  (∀ x ∈ Icc (0 : ℝ) (1/100), entropy x ≤ F x) ∧
  ∀ x ∈ Ioc (1/100 : ℝ) (1/2), ∃ m M δ : ℝ, m ≤ M ∧ 0 < δ ∧
    (∀ y ∈ Icc (x-δ) x, F y = F x + (y-x)*M) ∧
    ∀ d ∈ Ioo (0 : ℝ) 1, 1-exp (-(F x+(1-x)*m)) ≤ d → Plan F x d ∨ Plan F (1-x) (1-d)

variable {F : ℝ → ℝ} {x p : ℝ}

private theorem reflect {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : 1-y ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr hy.2, sub_le_self _ hy.1⟩

private theorem Plan.offer (hs : SymmetricProfile F) (hx : x ∈ Icc (0 : ℝ) 1)
    (h : Plan F x p) : Offer F (1-x) p := by
  obtain ⟨w,u,P,Q,a,b,c,e,hw,hu,hP,hQ,hd,_,h₁,h₂,hb,ht⟩ := h
  refine ⟨w,1,u,a,b,c,e,hw,zero_le_one,hu,?_,?_,?_,?_⟩
  · simpa only [one_mul] using h₁
  · intro y hy
    have hh := h₂ (1-y) (reflect hy)
    rwa [hs y hy, sub_sub_cancel, add_comm] at hh
  · rcases ht with h | ⟨rfl,h⟩
    · exact h.bound hw hu hP.1 hQ.1
    · exact h.bound hw hP.1 hd.le
  · rwa [sub_sub_cancel, add_comm w 1, hs x hx]

private theorem Offer.flip (hs : SymmetricProfile F) (hx : x ∈ Icc (0 : ℝ) 1)
    (h : Offer F x p) : Offer F (1-x) (1-p) := by
  obtain ⟨w,u,v,a,b,c,d,hw,hu,hv,h₁,h₂,ht,hb⟩ := h
  refine ⟨w,v,u,c,d,a,b,hw,hv,hu,?_,?_,?_,?_⟩
  · intro y hy
    have hh := h₂ (1-y) (reflect hy)
    rwa [hs y hy, sub_sub_cancel, add_comm] at hh
  · intro y hy
    have hh := h₁ (1-y) (reflect hy)
    rwa [hs y hy, sub_sub_cancel, add_comm] at hh
  · rwa [sub_sub_cancel, add_comm]
  · rw [hs x hx, sub_sub_cancel]
    linarith only [hb]

private theorem Eligible.flip (hs : SymmetricProfile F) (hx : x ∈ Ioo (0 : ℝ) 1)
    (h : Eligible F x p) : Eligible F (1-x) (1-p) := by
  obtain ⟨ε,hε,h⟩ := h
  refine ⟨min ε (min x (1-x)), lt_min hε (lt_min hx.1 (sub_pos.mpr hx.2)), ?_⟩
  intro t ht ht'
  obtain ⟨he,hx',hu⟩ := (show t < ε ∧ t < x ∧ t < 1-x by simpa [lt_min_iff] using ht')
  have hp := sub_pos.mpr (hx'.trans hx.2)
  have ha : x/(1-t) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hx.1.le hp.le,(div_le_one hp).mpr (by linarith)⟩
  have hb : (x-t)/(1-t) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) hp.le,(div_le_one hp).mpr (by linarith [hx.2])⟩
  rw [hs x ⟨hx.1.le,hx.2.le⟩, sub_sub_cancel,
    show (1-x-t)/(1-t) = 1-x/(1-t) by field_simp; ring,
    show (1-x)/(1-t) = 1-(x-t)/(1-t) by field_simp; ring,
    hs _ ha, hs _ hb]
  exact (h t ht he).symm

private theorem Eligible.gate (hx : x ∈ Ioo (0 : ℝ) 1) (hp : 0 < p) (h : Eligible F x p)
    {m M δ : ℝ} (hm : m ≤ M) (hδ : 0 < δ)
    (hleft : ∀ y ∈ Icc (x-δ) x, F y = F x + (y-x)*M) :
    1-exp (-(F x+(1-x)*m)) ≤ 1-p := by
  obtain ⟨ε,hε,he⟩ := h
  obtain ⟨t,ht,ht'⟩ := exists_between (lt_min hε (lt_min (lt_min hδ hx.1) zero_lt_one))
  simp only [lt_min_iff] at ht'
  have hu := sub_pos.mpr ht'.2.2
  have hs : (x-t)/(1-t) ∈ Icc (x-δ) x := by
    refine ⟨(le_div_iff₀ hu).mpr ?_, (div_le_iff₀ hu).mpr ?_⟩
    · linarith only [ht'.2.1.1, mul_nonneg ht.le (sub_nonneg.mpr ht'.2.1.2.le),
        mul_le_mul_of_nonneg_left ht'.2.1.1.le hu.le]
    · linarith only [mul_le_mul_of_nonneg_right hx.2.le ht.le]
  have H := (he t ht ht'.1).1
  rw [hleft _ hs, mul_add, ← mul_assoc, mul_sub (1-t) _ x, mul_div_cancel₀ _ hu.ne'] at H
  apply sub_le_sub_left
  apply (log_le_iff_le_exp hp).mp
  apply le_of_mul_le_mul_left _ ht
  linarith only [H, mul_le_mul_of_nonneg_left hm (mul_nonneg ht.le (sub_nonneg.mpr hx.2.le))]

private theorem at_edge (hx : x ∈ Icc (0 : ℝ) (1/100)) : (9/2)*x ≤ entropy x := by
  rcases hx.1.eq_or_lt with h | h
  · simp [← h, entropy]
  have h₀ : (1:ℝ)/100 < exp (-(9/2)) := by
    have ht := minus_sound (n := 1) (d := 100) (x := 450000000000) (by decide +kernel) (by decide)
    norm_num [val,scale] at ht
    exact ht
  have ha := (log_le_iff_le_exp h).mpr (hx.2.trans h₀.le)
  have hc : 0 ≤ 1-x := by linarith [hx.2]
  have hb := log_nonpos hc (sub_le_self 1 h.le)
  unfold entropy
  linarith only [mul_le_mul_of_nonneg_left ha h.le, mul_nonpos_of_nonneg_of_nonpos hc hb]

private theorem left_offer (hf : ProfileCriterion F) (hx : x ∈ Ioc (1/100 : ℝ) (1/2))
    (hp : p ∈ Ioo (0 : ℝ) 1) (h : Eligible F x p) : Offer F x p := by
  obtain ⟨m,M,δ,hm,hδ,hleft,hplan⟩ := hf.2.2.2 x hx
  have hs := hf.2.1
  have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hh : x ∈ Icc (0 : ℝ) 1 := ⟨hx'.1.le,hx'.2.le⟩
  have hd : 1-p ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hp.2,sub_lt_self _ hp.1⟩
  rcases hplan _ hd (h.gate hx' hp.1 hm hδ hleft) with hd' | hd'
  · simpa only [sub_sub_cancel] using (hd'.offer hs hh).flip hs (reflect hh)
  · simpa only [sub_sub_cancel] using hd'.offer hs (reflect hh)

theorem ProfileCriterion.cover (hf : ProfileCriterion F) : Cover F := by
  have hs := hf.2.1
  refine ⟨hf.1,?_,?_⟩
  · intro x hx
    rw [hs x ⟨hx.1, by linarith [hx.2]⟩]
    exact and_self_iff.mpr ((at_edge hx).trans (hf.2.2.1 _ hx))
  intro x hx p hp he
  rcases le_total x (1/2) with h | h
  · exact left_offer hf ⟨hx.1,h⟩ hp he
  have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hd : 1-p ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hp.2,sub_lt_self _ hp.1⟩
  have hr := left_offer hf ⟨by linarith [hx.2],by linarith⟩ hd (he.flip hs hx')
  simpa only [sub_sub_cancel] using hr.flip hs (reflect ⟨hx'.1.le,hx'.2.le⟩)

end TruthMines.RamseyPriceBarrier
