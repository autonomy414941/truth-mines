module

public import TruthMines.Results.NikodymNeighborhoods.Candidates
public import TruthMines.Results.NikodymNeighborhoods.Sections

/-!
# Visibility in one oriented block

A visible point is at least 1/v from the origin of its band.
The upper cutoff on the line parameter can be arbitrarily large.
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.Results.NikodymNeighborhoods.Uniform

def fan (z : Plane → ℝ) (k : ℕ) (ε R : ℝ) :=
  {q | ∃ p ∈ square, ∃ t : ℝ, ε ≤ side k * t ∧ |t| ≤ R ∧ ray z p t = q}

namespace Schedule

variable (s : Schedule)

def Visible (ε : ℝ) (k : ℕ) := 2 / s.v k ≤ ε

variable {ε x y t R : ℝ} {k : ℕ} {p : Plane}

theorem visible (he : 0 < ε) : ∀ᶠ k in atTop, s.Visible ε k := by
  have ht : Tendsto (fun k => 2 / s.v k) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using s.grows.inv_tendsto_atTop.const_mul 2
  exact ht.eventually_le_const he

lemma bounds_at_slice (h : s.Visible ε k) (hp : p ∈ square) (ht : ε ≤ side k * t)
    (ht' : |t| ≤ R) (hd : dist (x,y) (ray s.velocity p t) < radius (k+1)) :
    y ∈ Icc (-R-1) (R+2) ∧ (s.v k)⁻¹ ≤ s.height k (s.band k p) y ∧
      s.width k ≤ s.height k (s.band k p) y ∧ s.height k (s.band k p) y ≤ R+3 := by
  have hy : |y-(p.2+t)| < radius (k+1) := abs_snd hd
  have hu : radius (k+1) ≤ 1 := dyad_one _
  have hx : radius (k+1) ≤ (s.v k)⁻¹ :=
    (radius_le_inv k).trans (by
      simpa only [one_div] using one_div_le_one_div_of_le (s.v_pos k) (s.bounds k).2)
  have hw : s.width k ≤ 1 := dyad_one _
  have hv := inv_pos.mpr (s.v_pos k)
  obtain ⟨hl,hh⟩ := s.offset k hp
  have h0 := le_trans h ht
  rw [div_eq_mul_inv] at h0
  rw [abs_lt] at hy
  rw [abs_le] at ht'
  refine ⟨⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩,?_⟩
  unfold height at hl hh ⊢
  rcases sides k with hs|hs <;> rw [hs] at h0 hl hh ⊢ <;>
    exact ⟨by linarith [s.width_pos k],by linarith,by linarith⟩

lemma line_error (hp : p ∈ square) (ht : |t| ≤ R)
    (hd : dist (x,y) (ray s.velocity p t) < radius (k+1)) :
    |x - eval (s.line p (k+1)) y| ≤ (11+4*R) * tailScale (k+1) := by
  obtain ⟨hl,hu⟩ := s.line_fits hp (k+1)
  have he : |p.1 - eval (s.line p (k+1)) p.2| ≤ 2 * radius (k+1) := by
    rw [abs_of_nonneg hl]
    exact hu.trans (mul_le_mul_of_nonneg_right (s.reserve_bounds _).2 (radius_pos _).le)
  have hr : radius (k+1) ≤ tailScale (k+1) :=
    le_mul_of_one_le_left (radius_pos _).le (by exact_mod_cast size_pos (k+1))
  exact (ray_error (show radius (k+1) ≤ 1 from dyad_one _) (s.velocity_bound p)
    (s.velocity_error p (k+1)) he ht hd).trans (by linarith)

def stop (k i : ℕ) (y : ℝ) :=
  halt (s.root k) (s.height k i y) (size k)

lemma stop_le {i : ℕ} (h : (s.v k)⁻¹ ≤ s.height k i y) :
    s.stop k i y ≤ size k :=
  halt_le (s.root_pos k) (Real.sqrt_le_sqrt h) _

end Schedule

end TruthMines.Results.NikodymNeighborhoods.Uniform
