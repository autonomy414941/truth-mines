module

public import TruthMines.HardSquareMixing.Geometry

/-!
# Finite checks for a contraction of log vacancy costs

Each type has values at common knots. A test for one segment gives a
common nonnegative slope and one intercept for each child. It checks
upper supports at all child knots and a parent tangent at both ends of
the segment. Linear interpolation handles the continuum.
-/

@[expose] public section

namespace TruthMines.HardSquareMixing

noncomputable section

open Real Set

variable {ι : Type} {A U α : ℝ} {g : Geometry ι}

def charge (c : ι → ℝ) (l : List (Site × ι)) := (l.map (fun p => c p.2)).sum

lemma charge_nonneg {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) (l : List (Site × ι)) :
    0 ≤ charge c l := by
  induction l with
  | nil => simp [charge]
  | cons p l ih => exact add_nonneg (hc p.2) ih

def Support (A : ℝ) (w : ι → ℝ → ℝ) (t : ℝ) (c : ι → ℝ) :=
  ∀ i, ∀ x ∈ Icc 0 (log (1+A)), w i x ≤ c i + t*x

structure Contraction (g : Geometry ι) (A U α : ℝ) where
  w : ι → ℝ → ℝ
  bounds : ∀ i, ∀ x ∈ Icc 0 (log (1+A)), w i x ∈ Icc 1 U
  test : ∀ i, ∀ x ∈ Icc 0 (log (1+A)), ∃ t c r,
    0 ≤ t ∧ (∀ j, 0 ≤ c j) ∧ 0 < r ∧ r ≤ A ∧ Support A w t c ∧
    tangent A r (charge c (g.slots i)) t x ≤ α * w i x

/-- Only indices up to and including m are used. -/
structure Grid (g : Geometry ι) (A U α : ℝ) where
  m : ℕ
  hm : 0 < m
  knot : ℕ → ℝ
  origin : knot 0 = 0
  last : log (1+A) ≤ knot m
  strict : ∀ k < m, knot k < knot (k+1)
  value : ι → ℕ → ℝ
  bounds : ∀ i k, k ≤ m → value i k ∈ Icc 1 U
  test : ∀ i k, k < m → ∃ t c r,
    0 ≤ t ∧ (∀ j, 0 ≤ c j) ∧ 0 < r ∧ r ≤ A ∧
    (∀ j h, h ≤ m → value j h ≤ c j + t*knot h) ∧
    (∀ h, h = k ∨ h = k+1 →
      tangent A r (charge c (g.slots i)) t (knot h) ≤ α * value i h)

def mix (u a b : ℝ) := (1-u)*a + u*b

lemma mix_mono {u a b c d : ℝ} (hu : u ∈ Icc 0 1) (ha : a ≤ c) (hb : b ≤ d) :
    mix u a b ≤ mix u c d :=
  add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu.2))
    (mul_le_mul_of_nonneg_left hb hu.1)

lemma mix_const (u a : ℝ) : mix u a a = a := by unfold mix; ring

lemma Grid.bracket (G : Grid g A U α) {x : ℝ} (hx : x ∈ Icc 0 (log (1+A))) :
    ∃ k < G.m, ∃ u ∈ Icc 0 1, x = mix u (G.knot k) (G.knot (k+1)) := by
  have find (n : ℕ) (hn : 0 < n) (h : x ≤ G.knot n) :
      ∃ k < n, G.knot k ≤ x ∧ x ≤ G.knot (k+1) := by
    induction n with
    | zero => omega
    | succ k ih =>
      by_cases hk : G.knot k ≤ x
      · exact ⟨k,by omega,hk,h⟩
      have hk0 : k ≠ 0 := by
        rintro rfl
        exact hk (G.origin.le.trans hx.1)
      obtain ⟨j,hj,e⟩ := ih (by omega) (le_of_not_ge hk)
      exact ⟨j,by omega,e⟩
  obtain ⟨k,hk,h₁,h₂⟩ := find _ G.hm (hx.2.trans G.last)
  have he := sub_pos.mpr (G.strict k hk)
  refine ⟨k,hk,(x-G.knot k)/(G.knot (k+1)-G.knot k),
    ⟨div_nonneg (sub_nonneg.mpr h₁) he.le, (div_le_one he).mpr (by linarith)⟩, ?_⟩
  unfold mix
  field_simp
  ring

/-- The selected segment and interpolation coefficient are shared by all types. -/
def Grid.extend (G : Grid g A U α) : Contraction g A U α := by
  choose k hk u hu hmix using fun x hx => G.bracket (x := x) hx
  let w (i : ι) (x : ℝ) :=
    if h : x ∈ Icc 0 (log (1+A)) then
      mix (u x h) (G.value i (k x h)) (G.value i (k x h + 1))
    else 0
  refine ⟨w, ?_, ?_⟩
  · intro i x hx
    dsimp only [w]
    rw [dite_eq_left hx]
    have l := G.bounds i _ (hk x hx).le
    have r := G.bounds i _ (hk x hx)
    exact ⟨(mix_const _ _).symm.le.trans (mix_mono (hu x hx) l.1 r.1),
      (mix_mono (hu x hx) l.2 r.2).trans (mix_const _ _).le⟩
  · intro i x hx
    obtain ⟨t,c,r,ht,hc,hr,hr',b,e⟩ := G.test i _ (hk x hx)
    refine ⟨t,c,r,ht,hc,hr,hr', ?_, ?_⟩
    · intro j y hy
      dsimp only [w]
      rw [dite_eq_left hy]
      apply le_trans (mix_mono (hu y hy) (b j _ (hk y hy).le) (b j _ (hk y hy)))
      conv_rhs => rw [hmix y hy]
      unfold mix
      exact le_of_eq (by ring)
    dsimp only [w]
    rw [dite_eq_left hx]
    have h := mix_mono (hu x hx) (e _ (.inl rfl)) (e _ (.inr rfl))
    conv_lhs => rw [hmix x hx]
    unfold mix tangent at h ⊢
    simp only [div_eq_mul_inv] at h ⊢
    linarith only [h]

end

end TruthMines.HardSquareMixing
