module

public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section

/-! The scalar step of the slope-prefix comparison. We use the derivative
only from the left. The older unbounded slope-tail estimate is not an input. -/

noncomputable section
set_option autoImplicit false

namespace Projection.SlopePrefix

/-- Restriction to a maximizing prefix at k replaces the base by a line
through k with slope a. Below k the augmented capacity does not change.
Its slope is everywhere at most the probe width times a. -/
structure Contact (U V : ℝ → ℝ) (k w a : ℝ) : Prop where
  convex : ConvexOn ℝ Set.univ V
  cap : ∀ s : ℝ, 0 ≤ s → V (k+s) - V k ≤ s * w * a
  agree : ∀ x : ℝ, x ≤ k → V x = U x

def loss (F U : ℝ → ℝ) (w x : ℝ) := w * F x - U x

def shifted (F V : ℝ → ℝ) (k w a s : ℝ) := w * (F k + s * a) - V (k+s)

variable {F U V : ℝ → ℝ} {k w a s : ℝ}

theorem Contact.lower (h : Contact U V k w a) (hs : 0 ≤ s) :
    loss F U w k ≤ shifted F V k w a s := by
  unfold shifted loss
  have hu := h.agree k le_rfl
  linarith only [h.cap s hs, hu]

/-- Any lower supporting slope of the augmented capacity at the contact
point suffices. Such a slope can be obtained using only two evaluations. -/
theorem Contact.upper (h : Contact U V k w a) (hs : 0 ≤ s)
    {r p : ℝ} (hr : 0 < r) (hp : r * p ≤ U k - U (k-r)) :
    shifted F V k w a s ≤ loss F U w k + s * (w*a-p) := by
  unfold shifted loss
  have he := h.agree k le_rfl
  rcases hs.eq_or_lt with h0|hs
  · simp [← h0, he]
  have h' := h.convex.slope_mono_adjacent (Set.mem_univ (k-r)) (Set.mem_univ (k+s))
    (show k-r < k by linarith) (show k < k+s by linarith)
  rw [show k - (k-r) = r by ring, show k+s-k = s by ring,
    he, h.agree _ (by linarith)] at h'
  have hl : p ≤ (U k - U (k-r))/r := (le_div_iff₀ hr).mpr (by rwa [mul_comm])
  have hu := (le_div_iff₀ hs).mp (hl.trans h')
  linarith only [hu]

/-- On a common interval of actual probe widths, the two restricted
prefix ranks force an inequality with no multiple of a second difference. -/
theorem cancel {oldT oldt leftT leftt rightT rightt T t c e u v b d E : ℝ}
    (h : leftT - leftt + (rightT - rightt) - (T-t)*b - E ≤ oldT-oldt) :
    T * (b + (u+v)*d) - oldT - (t * (b + (u+v)*d) - oldt) ≤
      ((T-c) * (b+v*d) - leftT - ((t-c) * (b+v*d) - leftt)) +
      ((T-e) * (b+u*d) - rightT - ((t-e) * (b+u*d) - rightt)) + E := by
  linarith only [h]

/-- Upper transfer from three scalar contact estimates. -/
theorem transfer {T t c e u v d p q r E : ℝ}
    {U₀ U₁ U₂ U₃ U₄ U₅ V₀ V₁ V₂ V₃ V₄ V₅ : ℝ → ℝ}
    (h₀ : Contact U₀ V₀ k T a) (h₁ : Contact U₁ V₁ k t a)
    (h₂ : Contact U₂ V₂ k (T-c) a) (h₃ : Contact U₃ V₃ k (t-c) a)
    (h₄ : Contact U₄ V₄ k (T-e) a) (h₅ : Contact U₅ V₅ k (t-e) a)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : 0 < d)
    (hp : d * p ≤ U₁ k - U₁ (k-d))
    (hq : d * q ≤ U₂ k - U₂ (k-d))
    (hr : d * r ≤ U₄ k - U₄ (k-d))
    (h : V₂ (k+v) - V₃ (k+v) + (V₄ (k+u) - V₅ (k+u)) -
       (T-t) * F k - E ≤ V₀ (k+(u+v)) - V₁ (k+(u+v))) :
    loss F U₀ T k - loss F U₁ t k ≤
      (loss F U₂ (T-c) k - loss F U₃ (t-c) k) +
      (loss F U₄ (T-e) k - loss F U₅ (t-e) k) +
      ((u+v) * (t*a-p) + v * ((T-c)*a-q) + u * ((T-e)*a-r)) + E := by
  have hh := cancel (c:=c) (e:=e) (u:=u) (v:=v) (d:=a) h
  have h00 := h₀.lower (F:=F) (add_nonneg hu hv)
  have h11 := h₁.upper (F:=F) (add_nonneg hu hv) hd hp
  have h22 := h₂.upper (F:=F) hv hd hq
  have h33 := h₃.lower (F:=F) hv
  have h44 := h₄.upper (F:=F) hu hd hr
  have h55 := h₅.lower (F:=F) hu
  unfold shifted at *
  linarith only [h00,h11,h22,h33,h44,h55,hh]

end Projection.SlopePrefix
