module

public import TruthMines.Results.WilsonSlabOverlap.Trace

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

open scoped Quaternion
variable {n N M : ℕ} [NeZero n] {o : Plane} {z : Site n} {U W : Field n} {t K r δ : ℝ}

/-- A successful test controls the distance to the two centre elements.
This estimate still has the sign ambiguity. -/
theorem near_center (hn : 2 ≤ n) (hz : z 0 = 0)
    (h : U ∉ spoiled o N r z) (h' : refresh U W ∉ spoiled o N r z)
    (ht : 0 < t) (hK : 0 ≤ K) (hy : ∀ v, U ∉ noisy o N t K v z)
    (hy' : ∀ v, refresh U W ∉ noisy o N t K v z)
    (hm : t * (Fintype.card (Tests N) * rowError N r) ≤ 1)
    (hd : U ∉ unaligned o N M t z)
    (hl : (128*K+1)^2 < δ * ((N : ℝ)/2 * level M ^ 2)) :
    1-δ ≤ spinPair z (U,W) ^ 2 := by
  have hf := relative_floor hd (timeLink U z) (timeLink (refresh U W) z)
  have hc := relative_ceiling hn hz h h' ht.le hK hy hy' hm
  have hq : spinPair z (U,W) =
      (quat (timeLink U z * (timeLink (refresh U W) z)⁻¹)).re :=
    halfTrace_eq _
  rw [← hq] at hf
  have hw : (1 - spinPair z (U,W)^2) * ((N : ℝ)/2 * level M^2) ≤ (128*K+1)^2 := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hf (sq_nonneg t)).trans hc)
    apply le_of_eq
    field_simp
  have hh := lt_of_le_of_lt hw hl
  linarith [lt_of_mul_lt_mul_right hh (by positivity)]

omit [NeZero n] in
theorem re_wrap (g h : G) : (quat (wrap g h)).re = (quat h).re := by
  rw [wrap,re_gmul,inv_mul_cancel_left]

omit [NeZero n] in
theorem endpoint_chord (U W : Field n) (x : Site n) {a : Fin 4} (ha : 0 < a) :
    chord (wrap (U (x,a)) (timeLink U (shiftSite x a) *
      (timeLink (refresh U W) (shiftSite x a))⁻¹))
      (timeLink U x * (timeLink (refresh U W) x)⁻¹) =
    chord (ribbon U x a) (ribbon (refresh U W) x a) := by
  let s := timeLink U x
  let v := timeLink (refresh U W) x
  have he : wrap (U (x,a)) (timeLink U (shiftSite x a) *
      (timeLink (refresh U W) (shiftSite x a))⁻¹) =
      s * (ribbon U x a * (ribbon (refresh U W) x a)⁻¹) * v⁻¹ := by
    unfold s v wrap ribbon
    rw [refresh_spatial U W x ha,refresh_upper U W x ha]
    group
  rw [he,chord_right]
  change chord (s * _) s = _
  conv_lhs => rhs; rw [← mul_one s]
  rw [chord_left,chord_right_cancel]

omit [NeZero n] in
theorem local_change (U W : Field n) (x : Site n) {a : Fin 4} (ha : 0 < a)
    (h : chord (ribbon U x a) 1 ≤ r) (h' : chord (ribbon (refresh U W) x a) 1 ≤ r) :
    |spinPair (shiftSite x a) (U,W) - spinPair x (U,W)| ≤ 2*r := by
  have hh := endpoint_chord U W x ha
  have hl := (le_of_eq hh).trans ((chord_tri _ 1 _).trans
    (add_le_add h ((TruthMines.WilsonWeakCoupling.chord_comm _ _).le.trans h')))
  rw [chord_def] at hl
  have he := (abs_re_le _).trans hl
  rw [Quaternion.re_sub,re_wrap,← two_mul] at he
  simp only [spinPair,overlap,halfTrace_eq]
  exact he

def color (x : Site n) (p : Pair n) := decide (0 ≤ spinPair x p)

/-- At a reliable base the sign also agrees across both outgoing edges. -/
def reliable (o : Plane) (δ : ℝ) (x : Site n) (p : Pair n) :=
  1-δ ≤ spinPair x p ^ 2 ∧ ∀ s, color x p = color (shiftSite x (o.dir s)) p

omit [NeZero n] in
theorem same_color {p : Pair n} {x y : Site n}
    (h : 1-δ ≤ spinPair x p ^ 2) (hδ : δ ≤ 1/2)
    (hd : |spinPair y p - spinPair x p| ≤ 2*r) (hr : r ≤ 1/4) :
    color x p = color y p := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hd
  apply decide_eq_decide.mpr
  constructor <;> intro he <;> by_contra! hh <;> nlinarith

omit [NeZero n] in
theorem reliable_off {x : Site n} (hx : x 0 ≠ 0) (o : Plane) (hδ : 0 ≤ δ)
    (p : Pair n) : reliable o δ x p := by
  have h₁ (y : Site n) (hy : y 0 ≠ 0) : spinPair y p = 1 := by
    simp [spinPair,overlap,secondField,refresh,hy]
  exact ⟨by rw [h₁ x hx]; linarith, fun s => by
    have he : shiftSite x (o.dir s) 0 ≠ 0 := (shift_other x (o.dir_pos s).ne').trans_ne hx
    rw [color,color,h₁ x hx,h₁ _ he]⟩

theorem reliable_at (hn : 2 ≤ n)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) (hr : r ≤ 1/4)
    (h : U ∉ spoiled o N r z) (h' : refresh U W ∉ spoiled o N r z)
    (ht : 0 < t) (hK : 0 ≤ K) (hy : ∀ v, U ∉ noisy o N t K v z)
    (hy' : ∀ v, refresh U W ∉ noisy o N t K v z)
    (hm : t * (Fintype.card (Tests N) * rowError N r) ≤ 1)
    (hd : U ∉ unaligned o N M t z)
    (hl : (128*K+1)^2 < δ * ((N : ℝ)/2 * level M ^ 2)) :
    reliable o δ z (U,W) := by
  by_cases hz : z 0 = 0
  · have hc := near_center hn hz h h' ht hK hy hy' hm hd hl
    have hx : ClearCell U z o.a o.c r := by simpa using clean_cell h (Nat.zero_le _)
    have hx' : ClearCell (refresh U W) z o.a o.c r := by
      simpa using clean_cell h' (Nat.zero_le _)
    refine ⟨hc,fun s => same_color hc hδ' ?_ hr⟩
    cases s
    · exact local_change U W z o.hc hx.right hx'.right
    · exact local_change U W z o.ha hx.left hx'.left
  · exact reliable_off hz _ hδ _

end TruthMines.Results.WilsonSlabOverlap
