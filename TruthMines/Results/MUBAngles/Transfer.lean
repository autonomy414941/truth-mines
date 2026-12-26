module

public import TruthMines.Results.MUBAngles.Frame
public import TruthMines.Results.MUBAngles.Rotated
public import Mathlib.Analysis.Real.Sqrt

@[expose] public noncomputable section

namespace TruthMines.Results.MUBAngles

open Matrix

variable {X : Type*} [Fintype X] [DecidableEq X] {K : Type*} [Field K]
  {q : K} {b : X → X → K} {N d : ℕ}

def scaledGram (q : K) (b : X → X → K) (i j : X) :=
  if i = j then 1 else b i j / q

/-- Polynomial data of the marked frame after the coordinates of the vectors
have been eliminated. Only the scale and the cyclic phases are needed. -/
structure PhaseFrame (d : ℕ) (q : K) (b : X → X → K) : Prop where
  scale : q ^ 2 = d
  diag : ∀ i, b i i = 0
  edge : ∀ i j, (b i j = 0 ∧ b j i = 0) ∨ b i j * b j i = 1
  tight : ∀ i j, ∑ k, scaledGram q b i k * scaledGram q b k j = d * scaledGram q b i j
  rows : ∀ i, ∑ k, scaledGram q b i k = (d : K)

omit [Fintype X] in
lemma map_gram {L : Type*} [Field L] (e : K →+* L) (i j : X) :
    e (scaledGram q b i j) = scaledGram (e q) (fun u v => e (b u v)) i j := by
  simp only [scaledGram, apply_ite e, map_one, map_div₀]

theorem PhaseFrame.reflect {L : Type*} [Field L] (e : K →+* L)
    (h : PhaseFrame d (e q) (fun i j => e (b i j))) : PhaseFrame d q b where
  scale := e.injective (by rw [map_pow, map_natCast, h.scale])
  diag i := e.injective (by rw [map_zero, h.diag])
  edge i j := by
    simpa only [← map_mul, map_eq_zero_iff e e.injective,
      map_eq_one_iff e e.injective] using h.edge i j
  tight i j := e.injective (by simpa only [map_sum, map_mul, map_gram, map_natCast] using h.tight i j)
  rows i := e.injective (by simpa only [map_sum, map_gram, map_natCast] using h.rows i)

lemma PhaseFrame.sum_phases (h : PhaseFrame d q b) (hd : 0 < d) (i : X) (hq : q ≠ 0) :
    ∑ j, b i j = (d-1 : ℕ) * q := by
  have he (j) : scaledGram q b i j = (if i = j then 1 else 0) + b i j / q := by
    by_cases hij : i = j <;> simp [scaledGram, hij, h.diag]
  have hs := h.rows i
  simp only [he, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    div_eq_mul_inv, ← Finset.sum_mul] at hs
  rw [Nat.cast_sub hd, Nat.cast_one, ← div_eq_iff hq]
  linear_combination hs

private lemma fixed_scale (x : ℂ) (hx : x^2 = d) : star x = x := by
  have hs : x^2 = (Real.sqrt d : ℂ)^2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast, hx]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with e|e <;> simp [e]

variable [CharZero K] {m : ℕ} {I : K}

omit [Fintype X] [DecidableEq X] in
private lemma preserved_phase [NeZero N] (f : Factors N m I b) (e : K →+* ℂ)
    {i j : X} (hh : b i j ≠ 0) : e (b i j) * star (e (b i j)) = 1 := by
  have he : e I ^ 2 = -1 := by rw [← map_pow, f.i_sq, map_neg, map_one]
  have hi : star (e I) = -e I := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (he.trans Complex.I_sq.symm) with h|h <;> simp [h]
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr f.odd.pos.ne'
  have hr : f.root i j ^ N = 1 := (f.torsion i j).resolve_left fun hz => by
    have := f.factor i j
    rw [hz, zero_mul] at this
    exact mul_ne_zero f.scale_ne hh this
  have hs : e (f.root i j) * star (e (f.root i j)) = 1 := by
    have hn := Complex.norm_eq_one_of_pow_eq_one
      (show e (f.root i j) ^ N = 1 by rw [← map_pow, hr, map_one]) (NeZero.ne _)
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
    norm_num
  have hpy : (f.a i j : ℂ)^2 + (f.c i j : ℂ)^2 = (m : ℂ)^2 := by
    exact_mod_cast f.pythagoras i j
  have hfac := congrArg e (f.factor i j)
  simp only [map_mul, map_add, map_intCast, map_natCast] at hfac
  apply mul_left_cancel₀ (mul_ne_zero hm hm)
  rw [mul_mul_mul_comm, show (m : ℂ)*star (e (b i j)) = star ((m : ℂ)*e (b i j)) by
    rw [star_mul, star_natCast, mul_comm], hfac, star_mul, mul_comm (star _) (star (e _)),
    mul_mul_mul_comm, hs, one_mul, star_add, star_mul, star_intCast, star_intCast, hi, mul_one]
  linear_combination hpy - (f.c i j : ℂ)^2 * he

def twistedGram (e : K →+* ℂ) (q : K) (b : X → X → K) : Matrix X X ℂ :=
  Matrix.of fun i j => e (scaledGram q b i j)

theorem PhaseFrame.transfer [NeZero N] (h : PhaseFrame d q b) (f : Factors N m I b) (e : K →+* ℂ) :
    Frame d (twistedGram e q b) where
  herm := by
    apply Matrix.ext
    intro i j
    have hs : star (e q) = e q := fixed_scale _ (d := d) (by rw [← map_pow, h.scale, map_natCast])
    have he : star (e (b j i)) = e (b i j) := by
      rcases h.edge j i with ⟨hl,hr⟩|hp
      · simp [hl,hr]
      · have hn := left_ne_zero_of_mul_eq_one hp
        apply mul_left_cancel₀ (show e (b j i) ≠ 0 by simp [hn])
        rw [preserved_phase f e hn, ← map_mul, hp, map_one]
    simp only [conjTranspose_apply, twistedGram, of_apply, scaledGram, apply_ite e, map_one,
      map_div₀, apply_ite star, star_one, star_div₀, he, hs, eq_comm (a := j) (b := i)]
  tight i j := by
    simpa only [map_sum, map_mul, map_natCast, twistedGram, of_apply] using congrArg e (h.tight i j)
  rows i := by
    simpa only [map_sum, map_natCast, twistedGram, of_apply] using congrArg e (h.rows i)

end TruthMines.Results.MUBAngles
