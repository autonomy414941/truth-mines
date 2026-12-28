module

public import TruthMines.Results.SquarefulTriples.EllipseRows

/-!
# The number of rows and columns in reduced coordinates
-/

open Finset

@[expose] public noncomputable section

namespace SquarefulTriples.Grid.Quad

variable {L : AddSubgroup Dir} {q : Quad} {u v w : Dir} {t s X : ℝ}

def Short (q : Quad) (t s : ℝ) : Prop := ∀ w : Dir, w ≠ 0 → s^2 ≤ t * q.val w

def band (r : ℝ) := Icc (-⌊2*r⌋) ⌊2*r⌋

lemma band_card {r : ℝ} (hr : 0 ≤ r) : (#(band r) : ℝ) ≤ 4*r+1 := by
  have hh : 0 ≤ ⌊2*r⌋ := Int.floor_nonneg.mpr (by positivity)
  rw [band,Int.card_Icc,← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
  push_cast
  linarith [Int.floor_le (2*r)]

private lemma band_mem {i : ℤ} (hs : 0 < s) (hX : 0 ≤ X)
    (hi : s^2*(i:ℝ)^2 ≤ 2*X^2) : i ∈ band (X/s) := by
  have h : (|i| : ℤ) ≤ ⌊2*(X/s)⌋ := by
    rw [Int.le_floor,Int.cast_abs,← mul_div_assoc,le_div_iff₀ hs,← sq_le_sq₀ (by positivity) (by positivity),
      mul_pow,sq_abs]
    nlinarith
  exact mem_Icc.mpr (abs_le.mp h)

lemma coords (h : q.Reduced L u v) (ht : 0 < t) (hs : 0 < s) (hX : 0 ≤ X)
    (hmin : q.Short t s) (w : Dir) (hw : w ∈ q.window u v t X) :
    w.1 ∈ band (X/s) ∧ w.2 ∈ band (X/s) := by
  have hx : (q.val u : ℝ)*(w.1:ℝ)^2 + (q.val v : ℝ)*(w.2:ℝ)^2 ≤ 2*q.val (mix u v w) :=
    by exact_mod_cast q.lower u v w h
  have hu := mul_le_mul_of_nonneg_right (hmin u h.left_ne) (sq_nonneg (w.1 : ℝ))
  have hv := mul_le_mul_of_nonneg_right (hmin v h.right_ne) (sq_nonneg (w.2 : ℝ))
  change t * ↑(q.val (mix u v w)) ≤ X^2 at hw
  have hh : s^2*(w.1:ℝ)^2 + s^2*(w.2:ℝ)^2 ≤ 2*X^2 := by
    linarith [mul_le_mul_of_nonneg_left hx ht.le]
  exact ⟨band_mem hs hX ((le_add_of_nonneg_right (by positivity)).trans hh),
    band_mem hs hX ((le_add_of_nonneg_left (by positivity)).trans hh)⟩

def disk (q : Quad) (L : AddSubgroup Dir) (t X : ℝ) :=
  {w : Dir | w ∈ L ∧ t * q.val w ≤ X^2}

lemma disk_image (h : Frame L u v) :
    mix u v '' q.window u v t X = q.disk L t X := by
  ext w
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨h.mem p,hp⟩
  · intro hw
    obtain ⟨a,rfl⟩ := h.onto hw.1
    exact ⟨a,hw.2,rfl⟩

lemma disk_finite (h : Full L) (ht : 0 < t) (hs : 0 < s) (hX : 0 ≤ X)
    (hmin : q.Short t s) : (q.disk L t X).Finite := by
  obtain ⟨u,v,f⟩ := q.reduction h
  rw [← disk_image f.toFrame]
  exact (rows ht (coords f ht hs hX hmin)).1.finite.image _

lemma disk_card (h : Frame L u v) : (q.disk L t X).ncard = (q.window u v t X).ncard := by
  rw [← disk_image h]
  exact Set.ncard_image_of_injective _ h.injective

end SquarefulTriples.Grid.Quad
