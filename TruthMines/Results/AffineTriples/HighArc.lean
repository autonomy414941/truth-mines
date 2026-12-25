/-
Adapted from Green24/SharpHighArc.lean by 102 GPT-6.3 Astra agents.
https://doi.org/10.5281/zenodo.25136342
Apache-2.0. See LICENSE-Apache-2.0 and NOTICE.
Modified for the quantitative integer argument and the Truth Mines module system.
-/
module

public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.Convex.Jensen
public import TruthMines.Results.AffineTriples.HighDefs

/-!
# Endpoint and vertex test for the singleton score

After completing the square, each kernel contributes three squared positive
parts of affine functions of slope `±1`. Add these successively. Wherever
the new hinge is active, its square cancels the negative quadratic term,
so convexity gives the bound from the endpoints of that piece.
-/

@[expose] public section

namespace TruthMines.Results.AffineTriples.Hi

noncomputable section

/-- `r` is the sum so far; `P` records where all its hinges are inactive. -/
private structure Hinges (r : ℝ → ℝ) (P : ℝ → Prop) : Prop where
  nonneg (x : ℝ) : 0 ≤ r x
  convex : ConvexOn ℝ Set.univ r
  bound {s U m C : ℝ} : 0 ≤ s → s ≤ U →
    r 0 - (0-m)^2 ≤ C → r U - (U-m)^2 ≤ C →
    (0 ≤ m → m ≤ U → P m → 0 ≤ C) → r s - (s-m)^2 ≤ C

private theorem hinges_zero : Hinges (fun _ => 0) (fun _ => True) := by
  refine ⟨fun _ => le_rfl, convexOn_const 0 convex_univ, ?_⟩
  intro s U m C hs hu h0 hU hmid
  rcases le_total m 0 with hm | hm
  · have hsq : (0-m)^2 ≤ (s-m)^2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr hm) (by linarith only [hs]) 2
    linarith only [h0, hsq]
  rcases le_total U m with hmu | hmu
  · have hsq : (m-U)^2 ≤ (m-s)^2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr hmu) (by linarith only [hu]) 2
    nlinarith only [hU, hsq]
  linarith only [hmid hm hmu trivial, sq_nonneg (s-m)]

private theorem hinge_convex {k : ℝ} {h : ℝ → ℝ}
    (hh : (∀ x, h x = x-k) ∨ (∀ x, h x = k-x)) :
    ConvexOn ℝ Set.univ (fun x => (max (h x) 0)^2) := by
  have hv : ConvexOn ℝ Set.univ h := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b _ _ hab
    obtain rfl := eq_sub_of_add_eq hab
    rcases hh with e | e <;> simp only [e, smul_eq_mul] <;> exact le_of_eq (by ring)
  have hp : ConvexOn ℝ Set.univ (fun x => max (h x) 0) :=
    hv.sup (convexOn_const 0 convex_univ)
  exact hp.pow (fun x _ => le_max_right (h x) 0) 2

/-- On the active side, interpolate between actual endpoints or the knot `k`,
where the previous bound is enough. -/
private theorem active_bound {r h : ℝ → ℝ} {s U m C k : ℝ}
    (hr : ConvexOn ℝ Set.univ r) (hh : (∀ x, h x = x-k) ∨ (∀ x, h x = k-x))
    (hs : 0 ≤ s) (hu : s ≤ U) (ha : 0 ≤ h s)
    (h0 : r 0 + (max (h 0) 0)^2 - (0-m)^2 ≤ C)
    (hU : r U + (max (h U) 0)^2 - (U-m)^2 ≤ C)
    (hk : 0 ≤ k → k ≤ U → r k - (k-m)^2 ≤ C) :
    r s + (max (h s) 0)^2 - (s-m)^2 ≤ C := by
  let g (x : ℝ) := r x + ((x-k)^2 - (x-m)^2)
  have hg : ConvexOn ℝ Set.univ g := by
    have hdiff : ConvexOn ℝ Set.univ (fun x : ℝ => (x-k)^2 - (x-m)^2) := by
      refine ⟨convex_univ, ?_⟩
      intro x _ y _ a b _ _ hab
      obtain rfl := eq_sub_of_add_eq hab
      simp only [smul_eq_mul]
      exact le_of_eq (by ring)
    exact hr.add hdiff
  have agree (x : ℝ) (hx : 0 ≤ h x) :
      r x + (max (h x) 0)^2 - (x-m)^2 = g x := by
    rw [max_eq_left hx]
    dsimp only [g]
    rcases hh with e | e <;> rw [e] <;> ring
  have knot (hl : 0 ≤ k) (hr' : k ≤ U) : g k ≤ C := by
    simpa [g, sub_eq_add_neg] using hk hl hr'
  have left : ∃ a, a ≤ s ∧ g a ≤ C := by
    by_cases hl : 0 ≤ h 0
    · rw [agree 0 hl] at h0
      exact ⟨0, hs, h0⟩
    have hks : 0 ≤ k ∧ k ≤ s := by
      rcases hh with e | e <;> rw [e] at hl ha <;> constructor <;> linarith only [hl, ha, hs]
    exact ⟨k, hks.2, knot hks.1 (hks.2.trans hu)⟩
  have right : ∃ b, s ≤ b ∧ g b ≤ C := by
    by_cases hu' : 0 ≤ h U
    · rw [agree U hu'] at hU
      exact ⟨U, hu, hU⟩
    have hks : s ≤ k ∧ k ≤ U := by
      rcases hh with e | e <;> rw [e] at hu' ha <;> constructor <;> linarith only [hu', ha, hu]
    exact ⟨k, hks.1, knot (hs.trans hks.1) hks.2⟩
  obtain ⟨a, has, hga⟩ := left
  obtain ⟨b, hsb, hgb⟩ := right
  rw [agree s ha]
  exact (hg.le_max_of_mem_Icc (Set.mem_univ a) (Set.mem_univ b)
    (show s ∈ Set.Icc a b from ⟨has, hsb⟩)).trans (max_le hga hgb)

private theorem hinges_step {r : ℝ → ℝ} {P : ℝ → Prop} (hr : Hinges r P)
    (k : ℝ) (h : ℝ → ℝ) (hh : (∀ x, h x = x-k) ∨ (∀ x, h x = k-x)) :
    Hinges (fun x => r x + (max (h x) 0)^2) (fun x => P x ∧ h x ≤ 0) := by
  refine ⟨fun x => add_nonneg (hr.nonneg x) (sq_nonneg _), hr.convex.add (hinge_convex hh), ?_⟩
  intro s U m C hs hu h0 hU hmid
  -- If the new hinge is active at the vertex, its value at one endpoint
  -- already pays for that endpoint's whole quadratic loss.
  have vertex : 0 ≤ m → m ≤ U → P m → 0 ≤ C := by
    intro hm hmu hp
    rcases le_total (h m) 0 with hi | hi
    · exact hmid hm hmu ⟨hp, hi⟩
    rcases hh with e | e
    · have hmax : U-m ≤ max (h U) 0 := by
        refine le_trans ?_ (le_max_left _ _)
        rw [e] at hi ⊢
        linarith only [hi]
      have hsq := pow_le_pow_left₀ (sub_nonneg.mpr hmu) hmax 2
      linarith only [hsq, hr.nonneg U, hU]
    · have hmax : m ≤ max (h 0) 0 := by
        refine le_trans ?_ (le_max_left _ _)
        rw [e] at hi ⊢
        linarith only [hi]
      have hsq := pow_le_pow_left₀ hm hmax 2
      nlinarith only [hsq, hr.nonneg 0, h0]
  have prev (x : ℝ) (hx : 0 ≤ x) (hxU : x ≤ U) : r x - (x-m)^2 ≤ C :=
    hr.bound hx hxU (by linarith only [h0, sq_nonneg (max (h 0) 0)])
      (by linarith only [hU, sq_nonneg (max (h U) 0)]) vertex
  rcases le_total (h s) 0 with ha | ha
  · simpa [max_eq_right ha] using prev s hs hu
  exact active_bound hr.convex hh hs hu ha h0 hU (prev k)

/-- Add exactly the three positive parts in `4 * phi x a b`. -/
private def layer (r : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  r x + (max (x-a-b) 0)^2 + (max (a-x-b) 0)^2 + (max (b-x-a) 0)^2

private theorem hinges_triangle {r : ℝ → ℝ} {P : ℝ → Prop} (hr : Hinges r P) (a b : ℝ) :
    Hinges (layer r a b) (fun x => P x ∧ |a-b| ≤ x ∧ x ≤ a+b) := by
  have h₁ := hinges_step hr (a+b) (fun x => x-a-b) (.inl (fun _ => by ring))
  have h₂ := hinges_step h₁ (a-b) (fun x => a-x-b) (.inr (fun _ => by ring))
  have h₃ := hinges_step h₂ (b-a) (fun x => b-x-a) (.inr (fun _ => by ring))
  refine ⟨h₃.nonneg, h₃.convex, ?_⟩
  intro s U m C hs hu h0 hU hmid
  apply h₃.bound hs hu h0 hU
  rintro hm hmu ⟨⟨⟨hp, hsum⟩, hab⟩, hba⟩
  exact hmid hm hmu ⟨hp, abs_le.mpr ⟨by linarith only [hba], by linarith only [hab]⟩,
    by linarith only [hsum]⟩

private theorem arcVal_le_iff {p y c d v w m : ℝ}
    (hm : 3*m = 3*(p+c+d) - (v+w) - 2*y) (M x : ℝ) :
    arcVal p y c d v w x ≤ M ↔
      layer (layer (fun _ => 0) v d) w c x - (x-m)^2 ≤
        4*M/3 - (m^2 - (v-d)^2 - (w-c)^2) := by
  have eq : 4 * arcVal p y c d v w x = 3 * (m^2 - (v-d)^2 - (w-c)^2 +
      (layer (layer (fun _ => 0) v d) w c x - (x-m)^2)) := by
    unfold arcVal phi layer
    linear_combination (-2*x) * hm
  constructor <;> intro h <;> linarith only [eq, h]

/-- The singleton arc is controlled by its endpoints and, only if all six
hinges are inactive there, the vertex. -/
theorem arc : Arc := by
  intro p y c d v w s U M m _ _ _ _ hs hu hm h0 hU hmid
  have scale := arcVal_le_iff hm M
  apply (scale s).2
  apply (hinges_triangle (hinges_triangle hinges_zero v d) w c).bound hs hu
    ((scale 0).1 h0) ((scale U).1 hU)
  rintro hm0 hmU ⟨⟨_, hv, hv'⟩, hw, hw'⟩
  linarith only [hmid hm0 hmU hv hv' hw hw']

end

end TruthMines.Results.AffineTriples.Hi
