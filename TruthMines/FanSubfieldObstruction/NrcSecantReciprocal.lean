import TruthMines.FanSubfieldObstruction.NrcSecantChart

/-!
# Reciprocal classes in the secant pencil

The first three affine syndromes annihilate every coordinate function of the
quartic NRC. On a reciprocal word they form a geometric progression. On the
conjugate secant their Hankel determinant cuts out its two poles.
-/

namespace TruthMines.FanSubfieldObstruction.NrcSecant

open Finset

variable {K : Type*} [Field K]

private def coord (φ : F9 →+* K) (c : Fin 5 → K) (u : Fin 10) : K :=
  ∑ j, c j * φ (base u j)

/-- A reciprocal height in the quotient by the five coordinate functions and scaling. -/
def ReciprocalClass (φ : F9 →+* K) (h : Fin 10 → K) : Prop :=
  ∃ s : K, (∀ x : F9, s ≠ φ x) ∧ ∃ a : K, a ≠ 0 ∧ ∃ c : Fin 5 → K,
    ∀ u : Fin 10, h u = coord φ c u + a *
      (if hu : u.val < 9 then (φ (node ⟨u.val,hu⟩) - s)⁻¹ else 0)

/-- Affine power syndrome. Degrees zero through two are invariant under coordinate shifts. -/
def moment (φ : F9 →+* K) (j : ℕ) (h : Fin 10 → K) : K :=
  ∑ i : Fin 9, φ (node i ^ j) * h i.castSucc

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem base_orthogonal : ∀ j : Fin 3, ∀ l : Fin 5,
    ∑ i : Fin 9, node i ^ j.val * base i.castSucc l = 0 := by decide +kernel

private theorem moment_coord (φ : F9 →+* K) (j : Fin 3) (c : Fin 5 → K) :
    moment φ j.val (coord φ c) = 0 := by
  unfold moment coord
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro l _
  calc
    _ = c l * φ (∑ i : Fin 9, node i ^ j.val * base i.castSucc l) := by
      simp only [map_sum, map_mul, mul_sum]
      exact sum_congr rfl fun i _ => by ring
    _ = 0 := by rw [base_orthogonal,map_zero,mul_zero]

private theorem power_sum : ∀ j : Fin 2, ∑ i : Fin 9, node i ^ j.val = 0 := by decide +kernel

private theorem recurrence (φ : F9 →+* K) {h : Fin 10 → K} (hr : ReciprocalClass φ h) :
    ∃ s : K, moment φ 1 h = s * moment φ 0 h ∧ moment φ 2 h = s * moment φ 1 h := by
  obtain ⟨s,hs,a,_,c,he⟩ := hr
  have hstep (j : Fin 2) : moment φ (j.val+1) h - s * moment φ j.val h = 0 := by
    let z := fun i : Fin 9 => φ (node i)
    let p := coord φ c
    have hid (i : Fin 9) : (z i - s) * h i.castSucc = (z i - s) * p i.castSucc + a := by
      have he' := he i.castSucc
      change h i.castSucc = p i.castSucc + a * (if _ : i.val < 9 then _ else _) at he'
      simp only [i.isLt, ↓reduceDIte] at he'
      change h i.castSucc = p i.castSucc + a * (z i - s)⁻¹ at he'
      rw [he',mul_add, ← mul_assoc, mul_comm (z i - s) a, mul_assoc,
        mul_inv_cancel₀ (sub_ne_zero.mpr (hs _).symm), mul_one]
    have hd (f : Fin 10 → K) :
        moment φ (j.val+1) f - s * moment φ j.val f =
          ∑ i : Fin 9, φ (node i ^ j.val) * ((z i - s) * f i.castSucc) := by
      simp only [moment, pow_succ, map_mul, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by dsimp only [z]; ring
    rw [hd]
    simp only [hid, mul_add, sum_add_distrib]
    rw [← hd, ← sum_mul, ← map_sum, power_sum, map_zero, zero_mul, add_zero]
    have h0 := moment_coord φ j.castSucc c
    have h1 := moment_coord φ j.succ c
    change moment φ j.val p = 0 at h0
    change moment φ (j.val+1) p = 0 at h1
    rw [h0,h1,mul_zero,sub_zero]
  exact ⟨s, sub_eq_zero.mp (hstep 0), sub_eq_zero.mp (hstep 1)⟩

/-- The first Hankel minor of a reciprocal class vanishes. -/
theorem reciprocal_moment_det (φ : F9 →+* K) {h : Fin 10 → K} (hr : ReciprocalClass φ h) :
    moment φ 0 h * moment φ 2 h - (moment φ 1 h)^2 = 0 := by
  obtain ⟨s,h1,h2⟩ := recurrence φ hr
  rw [h2,h1]
  ring

private def directionMoment (j : Fin 3) (b : Bool) : F9 :=
  ∑ i : Fin 9, node i ^ j.val * direction b i.castSucc

private theorem evaluated (φ : F9 →+* K) (t : K) (j : Fin 3) :
    moment φ j.val (height φ t) = φ (directionMoment j false) + t * φ (directionMoment j true) := by
  simp only [moment,height,directionMoment,mul_add,sum_add_distrib,map_sum,map_mul,mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by ring

private theorem secant_moments :
    directionMoment 0 false = 0 ∧ directionMoment 0 true = delta⁻¹ ∧
    directionMoment 1 false = 1 ∧ directionMoment 1 true = 0 ∧
    directionMoment 2 false = 0 ∧ directionMoment 2 true = 1 := by decide +kernel

theorem height_of_pole (φ : F9 →+* K) (t : K) (ht : ∀ x, t ≠ φ x)
    (he : t^2 = φ delta) (i : Fin 9) :
    height φ t i.castSucc = (φ (node i) - t)⁻¹ := by
  let x := node i
  have hden : φ x ^ 2 - φ delta ≠ 0 := by
    rw [← map_pow, ← map_sub]
    exact (map_ne_zero φ).mpr ((show ∀ y : F9, y^2 - delta ≠ 0 by decide) x)
  simp only [height,direction,Fin.val_castSucc,i.isLt,↓reduceDIte,Bool.false_eq_true,
    ↓reduceIte,map_div₀,map_sub,map_pow,map_one]
  change φ x / (φ x ^ 2 - φ delta) + t * (1 / (φ x ^ 2 - φ delta)) = (φ x - t)⁻¹
  field_simp [hden, sub_ne_zero.mpr (ht x).symm]
  linear_combination -he

/-- The reciprocal classes of the secant line are precisely the roots of its pole quadratic. -/
theorem reciprocalClass_iff (φ : F9 →+* K) (t : K) (ht : ∀ x, t ≠ φ x) :
    ReciprocalClass φ (height φ t) ↔ t^2 = φ delta := by
  constructor
  · intro hr
    obtain ⟨s,hs0,hs1⟩ := recurrence φ hr
    obtain ⟨h00,h01,h10,h11,h20,h21⟩ := secant_moments
    have h0 := evaluated φ t 0
    have h1 := evaluated φ t 1
    have h2 := evaluated φ t 2
    change moment φ 0 _ = _ at h0
    change moment φ 1 _ = _ at h1
    change moment φ 2 _ = _ at h2
    simp only [h00,h01,h10,h11,h20,h21,map_zero,map_one,map_inv₀,
      zero_add,mul_zero,add_zero,mul_one] at h0 h1 h2
    rw [h1,h0] at hs0
    rw [h2,h1,mul_one] at hs1
    rw [← hs1] at hs0
    field_simp [(map_ne_zero φ).mpr (show delta ≠ 0 by decide)] at hs0
    linear_combination -hs0
  · intro he
    refine ⟨t,ht,1,one_ne_zero,0, fun u => ?_⟩
    by_cases hu : u.val < 9
    · have e := height_of_pole φ t ht he ⟨u.val,hu⟩
      simpa [coord,hu] using e
    · simp [height,direction,hu,coord]

end TruthMines.FanSubfieldObstruction.NrcSecant
