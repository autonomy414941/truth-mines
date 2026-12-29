module

public import TruthMines.Results.WilsonWeakCoupling.Anchor
public import TruthMines.Results.WilsonWeakCoupling.Commuting
public import TruthMines.Results.WilsonWeakCoupling.Pass

/-!
# Initial alignment of small-volume cycles and the smoothing scale
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.WilsonWeakCoupling

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory SU2WilsonBessel

variable {L : ℕ} [NeZero L]

/-- An extensive mean-square curvature assumption. -/
def scale (L : ℕ) (s : ℝ) := Real.sqrt (1000000 * L^3 / s^2)

private def initial (L : ℕ) (s : ℝ) : ℝ := 1000000000 * (L:ℝ)^3 / s

theorem scale_sq (L : ℕ) (s : ℝ) : scale L s ^ 2 = 1000000 * L^3 / s^2 :=
  Real.sq_sqrt (by positivity)

private theorem scale_charge (L : ℕ) (s : ℝ) :
    36 * (L*(L*scale L s))^2 = (L:ℝ)^3 * (6000 * ((L:ℝ)^2/s))^2 := by
  simp only [mul_pow, scale_sq]
  ring

private theorem scaled_cycle (L : ℕ) {s a b : ℝ} (hs : 0 < s) (hL : (L:ℝ)^2 ≤ s)
    (ha : a ≤ (L:ℝ)^3 * (6000 * ((L:ℝ)^2/s)))
    (hb : b ≤ 36 * (L*(L*scale L s))^2) :
    2*a + 2*b ≤ (L:ℝ)^2 * initial L s := by
  rw [scale_charge] at hb
  let u := (L:ℝ)^2/s
  have hu : u ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by unfold u; positivity, (div_le_one hs).mpr hL⟩
  have hx : (6000*u)^2 ≤ 36000000*u := by
    linarith only [mul_le_mul_of_nonneg_left hu.2 hu.1]
  have h₁ := hb.trans (mul_le_mul_of_nonneg_left hx (by positivity))
  have h₂ : (L:ℝ)^2 * initial L s = (L:ℝ)^3 * (1000000000*u) := by
    unfold initial u
    ring
  rw [h₂]
  change a ≤ (L:ℝ)^3 * (6000*u) at ha
  linarith only [ha,h₁,mul_nonneg (by positivity : 0 ≤ (L:ℝ)^3) hu.1]

variable {U : Field L} {s : ℝ}

/-- A common circle of comparison fields with compatible small roots.
The comparison uses a single SU(2) frame on all sites. -/
private theorem short_box (hs : 0 < s) (hL : (L:ℝ)^2 ≤ s)
    (h : Control U 1 (scale L s)) :
    ∃ (e : Pole) (t : Fin 3 → ℝ) (F : Frame L), (∀ i, |t i| ≤ 4 / L) ∧
      ∀ i, delta F ((move U (fun j => e.atAngle (t j)) i)^[L] F)^2 ≤
        (L:ℝ)^2 * initial L s := by
  have h₀ : 0 < (L:ℝ) := by exact_mod_cast (NeZero.pos L)
  obtain ⟨y,hy,hy'⟩ := choose_site h
  obtain ⟨k,e,a,ha,hc⟩ := common_circle (fun i => loop U i y)
  let t := fun i => -(a i) / L
  refine ⟨e,t,frameAt U y,fun i => ?_, fun i => ?_⟩
  · unfold t
    rw [abs_div, abs_neg, abs_of_pos h₀]
    exact div_le_div_of_nonneg_right (ha i) h₀.le
  · refine (cycle_from_site U (fun j => e.atAngle (t j)) y i).trans
      (scaled_cycle L hs hL ?_ (hy' i))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have he : e.atAngle (t i) ^ L = (e.atAngle (a i))⁻¹ := by
      rw [e.pow, show L*t i = -a i by unfold t; field_simp, e.neg]
    have hd : chord ((e.atAngle (a i))⁻¹ * loop U i y) 1 =
        chord (loop U i y) (e.atAngle (a i)) := by
      rw [← chord_left (e.atAngle (a i)), mul_inv_cancel_left, mul_one]
    rw [he, hd]
    apply (hc i).trans
    have hu := hy k i
    rw [scale_charge] at hu
    exact le_of_sq_le_sq (le_of_mul_le_mul_left hu (by positivity)) (by positivity)

private theorem width (L : ℕ) [NeZero L] (hs : 1 ≤ s) :
    ∃ r : ℕ, 0 < r ∧ r ≤ L ∧ (r:ℝ)^2 ≤ s ∧ (r ≠ L → s ≤ 4*(r:ℝ)^2) := by
  let k := ⌊Real.sqrt s⌋₊
  have h₁ := Real.sq_sqrt (by linarith : 0 ≤ s)
  have hk : 1 ≤ k := Nat.le_floor (by
    push_cast
    nlinarith [Real.sqrt_nonneg s])
  have hl : 0 < L := NeZero.pos L
  have hk' : (k:ℝ) ≤ Real.sqrt s := Nat.floor_le (Real.sqrt_nonneg s)
  have hk'' : Real.sqrt s < (k:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨min L k, by omega, min_le_left _ _, ?_, ?_⟩
  · have h : ((min L k : ℕ):ℝ) ≤ k := by exact_mod_cast min_le_right L k
    exact (pow_le_pow_left₀ (by positivity) (h.trans hk') 2).trans_eq h₁
  · intro he
    rw [min_eq_right (by omega : k ≤ L)]
    have h : (1:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [Real.sqrt_nonneg s]

private theorem prepare (hs : 1 ≤ s) (h : Control U 1 (scale L s)) :
    ∃ (r : ℕ) (e : Pole) (t : Fin 3 → ℝ) (F : Frame L), r ≤ L ∧ (∀ i, |t i| ≤ 4) ∧
      Stage U (fun j => e.atAngle (t j)) r (scale L s) (initial L s) 0 F := by
  have hs' : 0 < s := by linarith
  have hL : 0 < L := NeZero.pos _
  obtain ⟨r,hr,hrL,hr',hl⟩ := width L hs
  have h₀ : 0 < initial L s := by unfold initial; positivity
  have h₁ : (r:ℝ)^2 * scale L s ^ 2 ≤ initial L s := by
    rw [scale_sq]
    unfold initial
    field_simp
    nlinarith
  have h₂ : r ≠ L → 4 * (L:ℝ)^3 ≤ (r:ℝ)^2 * initial L s := by
    intro he
    unfold initial
    field_simp
    nlinarith [hl he]
  have h₃ : ∃ (e : Pole) (t : Fin 3 → ℝ) (F : Frame L), (∀ i, |t i| ≤ 4 / r) ∧
      (r = L → ∀ i, delta F ((move U (fun j => e.atAngle (t j)) i)^[L] F)^2 ≤
        (r:ℝ)^2 * initial L s) := by
    by_cases he : r = L
    · subst r
      obtain ⟨e,t,F,ht,hF⟩ := short_box hs' hr' h
      exact ⟨e,t,F,ht,fun _ => hF⟩
    · obtain ⟨e,_,_⟩ := circle_through 1
      exact ⟨e,fun _ => 0,1,fun _ => by simp; positivity,fun he' => (he he').elim⟩
  obtain ⟨e,t,F,ht,hF⟩ := h₃
  have hq : Control U (fun j => e.atAngle (t j)) (scale L s) :=
    ⟨fun i j => e.commute (t i) (t j), h.bend_sq, h.nonneg⟩
  exact ⟨r,e,t,F,hrL,fun i => (ht i).trans (div_le_self (by norm_num) (by exact_mod_cast hr)),
    hq,h₀,hr,h₁,h₂,fun i => (e.near_one (t i)).trans (ht i),
    fun j hj => by omega,hF⟩

/-- A genuine flat connection, written in the original coordinates. -/
def flat (e : Pole) (t : Fin 3 → ℝ) (F : Frame L) : Field L :=
  fun i x => (F x)⁻¹ * (e.atAngle (t i) * F (x+axis L i))

omit [NeZero L] in
theorem flat_bend (e : Pole) (t : Fin 3 → ℝ) (F : Frame L) (i j : Fin 3) (x : Site L) :
    bend (flat e t F) i j x = 0 := by
  have he (a b : Fin 3) : flat e t F a x * flat e t F b (x + axis L a) =
      (F x)⁻¹ * ((e.atAngle (t a) * e.atAngle (t b)) *
        F (x + axis L a + axis L b)) := by
    unfold flat
    group
  rw [bend, he, he j i, e.commute, add_right_comm x, chord_self]

/-- Uniform discrete approximation by the flat orbit on the periodic
three-cube. The squared mean link error is O(1/s) if the squared mean
plaquette error is O(1/s²). This includes cubes of side one. -/
theorem near_flat (hs : 1 ≤ s)
    (hu : ∀ i j, ∑ x, bend U i j x ^ 2 ≤ 1000000 * L^3 / s^2) :
    ∃ (e : Pole) (t : Fin 3 → ℝ) (F : Frame L), (∀ i, |t i| ≤ 4) ∧
      ∀ i, ∑ x, chord (U i x) (flat e t F i x)^2 ≤ 10^35 * L^3 / s := by
  have hc : Control U 1 (scale L s) :=
    ⟨fun _ _ => rfl,fun i j => by rw [scale_sq]; exact hu i j, Real.sqrt_nonneg _⟩
  obtain ⟨r,e,t,_,hr,ht,hF⟩ := prepare hs hc
  obtain ⟨G,hG⟩ := smooth hF hr
  refine ⟨e,t,G,ht,fun j => ?_⟩
  have he (x) : chord (U j x) (flat e t G j x) =
      chord (G x) (move U (fun i => e.atAngle (t i)) j G x) := by
    rw [move_edge, flat, ← chord_left (G x) (U j x), mul_inv_cancel_left]
  simp only [he, ← delta_sq]
  apply (hG j).trans
  unfold initial
  have hs' : 0 < s := by linarith
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hs'.le
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end TruthMines.WilsonWeakCoupling
