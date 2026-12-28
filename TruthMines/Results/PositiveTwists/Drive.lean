module

public import TruthMines.Results.PositiveTwists.Correlation
public import TruthMines.Results.PositiveTwists.PrimePowers

/-! # Two shared real variables at every prime -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory
open scoped ComplexConjugate

/-- A row on the two local degrees of freedom, applied without conjugation. -/
def pairing (a b : ℂ × ℂ) := a.1 * b.1 + a.2 * b.2

def bothReal (x : ℂ × ℂ) : Prop := conj x.1 = x.1 ∧ conj x.2 = x.2

def reflected (x : ℂ × ℂ) := (conj x.1, conj x.2)

theorem coordinate_one (x : ℂ × ℂ) : ‖x.1‖ ≤ ‖x‖ := le_max_left _ _
theorem coordinate_two (x : ℂ × ℂ) : ‖x.2‖ ≤ ‖x‖ := le_max_right _ _

theorem pairing_bound {a b : ℂ × ℂ} {R S : ℝ} (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ S) :
    ‖pairing a b‖ ≤ 2 * R * S := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, two_mul, add_mul]
  have hr := (norm_nonneg _).trans ha
  exact add_le_add
    (mul_le_mul ((coordinate_one a).trans ha) ((coordinate_one b).trans hb) (norm_nonneg _) hr)
    (mul_le_mul ((coordinate_two a).trans ha) ((coordinate_two b).trans hb) (norm_nonneg _) hr)

namespace Rows

variable {ι : Type} {D : Rows ι} {B : ℝ} {v : ι → Nat.Primes → ℂ × ℂ}
variable {f g : ι → ℝ → ℂ} {ε : ℝ}

structure Columns (D : Rows ι) (B : ℝ) (v : ι → Nat.Primes → ℂ × ℂ) : Prop where
  pos : 1 ≤ B
  bound : ∀ i p, ‖v i p‖ ≤ B
  sym : ∀ i p, v (D.dual i) p = reflected (v i p)

theorem wave_kernel (D : Rows ι) (hB : 0 ≤ B) (p : Nat.Primes)
    {b : ι → ℂ} (hb : ∀ j, ‖b j‖ ≤ B) :
    D.KernelBound B (fun j w => b j * wave p w) := by
  have hw : Continuous (wave p) := by unfold wave inversePower; fun_prop
  refine ⟨hB, fun j => continuous_const.mul (hw.comp (line_cont _)),
    fun j => continuous_const.mul (hw.comp (line_cont _).neg), ?_⟩
  intro j w he
  rw [norm_mul]
  apply (mul_le_of_le_one_right (norm_nonneg _) (wave_le p he)).trans
  exact (hb j).trans (le_mul_of_one_le_right hB (D.height_one le_rfl _ _))

def radius (D : Rows ι) (B : ℝ) := 80 * B * D.mass

theorem radius_ge (D : Rows ι) (hb : 1 ≤ B) : 1 ≤ D.radius B :=
  one_le_mul_of_one_le_of_one_le (by linarith) D.mass_ge

variable [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

def drive (D : Rows ι) (v : ι → Nat.Primes → ℂ × ℂ) (f : ι → ℝ → ℂ) (p : Nat.Primes) :=
  (D.layer f (fun j w => (v j p).1 * wave p w),
   D.layer f (fun j w => (v j p).2 * wave p w))

omit [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem Columns.first (h : D.Columns B v) (p : Nat.Primes) :
    D.KernelBound B (fun j w => (v j p).1 * wave p w) :=
  D.wave_kernel (zero_le_one.trans h.pos) p fun j => (coordinate_one _).trans (h.bound j p)

omit [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem Columns.second (h : D.Columns B v) (p : Nat.Primes) :
    D.KernelBound B (fun j w => (v j p).2 * wave p w) :=
  D.wave_kernel (zero_le_one.trans h.pos) p fun j => (coordinate_two _).trans (h.bound j p)

theorem Columns.size (h : D.Columns B v) (hf : D.Boundary f) (p : Nat.Primes) :
    ‖D.drive v f p‖ ≤ D.radius B :=
  max_le ((h.first p).control hf) ((h.second p).control hf)

theorem Columns.real (h : D.Columns B v) (hf : D.Boundary f) (p : Nat.Primes) :
    bothReal (D.drive v f p) := by
  have he (w : ℂ) : wave p (conj w) = conj (wave p w) := by
    rw [wave, wave, ← inversePower_conj, map_sub, map_div₀, map_one, map_ofNat]
  constructor
  · exact (layer_conj hf (h.first p) (h.first p)
      (by intro j w _; simp only [h.sym, reflected, he, map_mul])).symm
  · exact (layer_conj hf (h.second p) (h.second p)
      (by intro j w _; simp only [h.sym, reflected, he, map_mul])).symm

theorem Columns.move (h : D.Columns B v) (hf : D.Boundary f) (hg : D.Boundary g)
    (he : 0 ≤ ε) (hc : D.Close ε f g) (p : Nat.Primes) :
    ‖D.drive v f p - D.drive v g p‖ ≤ D.radius B * ε := by
  have hh : 2 * B * ε * D.mass ≤ D.radius B * ε := by
    unfold radius
    have := h.pos
    have := D.mass_ge
    linarith only [show 0 ≤ B * ε * D.mass by positivity]
  exact max_le (((h.first p).change hf hg he hc).trans hh)
    (((h.second p).change hf hg he hc).trans hh)

theorem Columns.first_order (h : D.Columns B v) (hf : D.Boundary f) (p : Nat.Primes)
    (a : ℂ × ℂ) (z : ℂ) :
    D.layer f (fun j w => pairing a (v j p) * kernelFactor p (z-w)) =
      pairing a (D.drive v f p) * rate p z := by
  have he : (fun j w => pairing a (v j p) * kernelFactor p (z-w)) =
      fun j w => rate p z * (a.1*((v j p).1 * wave p w) + a.2*((v j p).2 * wave p w)) := by
    funext j w
    rw [pairing, ← rate_wave]
    ring
  rw [he, layer_scale, layer_two hf (h.first p) (h.second p), mul_comm]
  rfl

end Rows

end TruthMines.Results.PositiveTwists
