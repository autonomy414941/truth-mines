module
public import TruthMines.Results.WilsonThinSlope.Statement
public import TruthMines.Results.WilsonThinSlope.Green
public import TruthMines.Results.WilsonThinSlope.RayEstimates
public import TruthMines.Results.WilsonThinSlope.WireOrigin


@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators Real ComplexConjugate

namespace TruthMines.Results.WilsonThinSlope

noncomputable section

def wave (n : ℕ) (k : X) (h : Lattice) : Axis → Jet :=
  wire n (‖k‖/n) (fine n k h)

def aliasRatio (n : ℕ) (k : X) (h : Lattice) : ℝ := ‖k‖/n/‖fine n k h‖

def ampInv (n : ℕ) (k : X) (h : Lattice) : Block :=
  let p := fine n k h
  inv (rayA (aliasRatio n k h) ‖p‖ (direction p))

def amp (n : ℕ) (k : X) (h : Lattice) : Block :=
  if h = 0 then 0 else ((‖fine n k h‖^2)⁻¹ : ℝ) • sandwich (wave n k h) (ampInv n k h)

def flatAmp (n : ℕ) (k : X) (h : Lattice) : Block :=
  if h = 0 then 0 else (dispersion (fine n k h))⁻¹ • sandwich (wave n k h) eye

def high (n : ℕ) (k : X) : Block := ((n:ℝ)^3)⁻¹ •  ∑ h ∈ aliases n, amp n k h

def highFlat (n : ℕ) (k : X) : Block := ((n:ℝ)^3)⁻¹ • ∑ h ∈ aliases n, flatAmp n k h

lemma high_ne {n : ℕ} (hn : 2 ≤ n) {k : X} (hk : k ∈ zone)
    {h : Lattice} (hh : h ≠ 0) : fine n k h ≠ 0 :=
  norm_pos_iff.mp ((div_pos Real.pi_pos (cast_pos hn)).trans_le (fine_large hn hk hh))

lemma norm_ext {p : X} (hp : extended p) : ‖p‖ ≤ 3*π := by
  have h (i : Axis) : p i ^ 2 ≤ (3*π/2)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hp i) _
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_sq_four]
  nlinarith [h 0,h 1,h 2,h 3]

lemma high_ray {n : ℕ} (hn : 2 ≤ n) {k : X} (hk : k ∈ zone)
    {h : Lattice} (hm : h ∈ aliases n) (hh : h ≠ 0) :
    (aliasRatio n k h, ‖fine n k h‖, direction (fine n k h)) ∈ rayBox := by
  have he := fine_mem hn hk hm
  have hr := norm_pos_iff.mpr (high_ne hn hk hh)
  refine ⟨⟨by unfold aliasRatio; positivity, ?_⟩, ⟨hr.le,norm_ext he⟩,
    direction_unit (high_ne hn hk hh), by rwa [radial_direction]⟩
  rw [aliasRatio, div_le_iff₀ hr]
  apply (div_le_div_of_nonneg_right (norm_zone hk) (cast_pos hn).le).trans
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (fine_large hn hk hh) (by norm_num)

lemma amp_eye {n : ℕ} {k : X} {h : Lattice} (hh : h ≠ 0) :
    flatAmp n k h = ((‖fine n k h‖^2)⁻¹ : ℝ) •
      sandwich (wave n k h)
        ((radial ‖fine n k h‖ (direction (fine n k h)) : ℂ)⁻¹ • eye) := by
  have hd := dispersion_radial ‖fine n k h‖ (direction (fine n k h))
  rw [radial_direction] at hd
  rw [flatAmp, ite_eq_right hh, hd, sandwich_scale, ← Complex.ofReal_inv,
    Complex.coe_smul, smul_smul, mul_inv]

lemma amp_sub {n : ℕ} {k : X} {h : Lattice} (hh : h ≠ 0) :
    amp n k h - flatAmp n k h = ((‖fine n k h‖^2)⁻¹ : ℝ) •
      sandwich (wave n k h) (ampInv n k h -
        ((radial ‖fine n k h‖ (direction (fine n k h)) : ℂ)⁻¹ • eye)) := by
  rw [amp, ite_eq_right hh, amp_eye hh, ← smul_sub, sandwich_delta]

lemma cutoff_lower {n : ℕ} (hn : 2 ≤ n) {j : L3} (hj : j ∈ slab n) :
    1 / ((n:ℝ)*span₃ n j^3) ≤ cutoff n j := by
  have hn' := cast_pos hn
  have hs := span_pos hn j
  apply le_min
  · rw [← one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h : 1 ≤ n * span₃ n j := by
      rw [← div_le_iff₀' hn', one_div]
      exact span_inv hn _
    calc
      _ = 1 * span₃ n j^2 := (one_mul _).symm
      _ ≤ (n*span₃ n j) * span₃ n j^2 := by gcongr
      _ = _ := by ring
  · field_simp
    nlinarith [span_le hn hj, Real.two_le_pi]

lemma cutoff_fine {n : ℕ} (hn : 2 ≤ n) {k : X} (hk : k ∈ zone)
    {i : Axis} {j : L3} (hj : j ∈ slab n) {a : ℤ} (hh : combine i j a ≠ 0) :
    (‖fine n k (combine i j a)‖^2)⁻¹ * aliasRatio n k (combine i j a) ≤
      8 * ‖k‖ * cutoff n j := by
  have hn' := cast_pos hn
  have hs := span_pos hn j
  have hp := norm_pos_iff.mpr (high_ne hn hk hh)
  rw [aliasRatio]
  calc
    _ = 8 * ‖k‖ * (1 / (n * (2 * ‖fine n k (combine i j a)‖)^3)) := by field_simp; ring
    _ ≤ 8 * ‖k‖ * (1 / (n * span₃ n j^3)) := by
      gcongr
      exact span_fine hn hk hh
    _ ≤ _ := by gcongr; exact cutoff_lower hn hj

end

end TruthMines.Results.WilsonThinSlope
