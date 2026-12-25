module

public import TruthMines.Results.NikodymNeighborhoods.Stage

/-!
# Horizontal covers at the selected scale
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.Results.NikodymNeighborhoods

open scoped Classical

lemma union_bound {ι : Type*} (I : Finset ι) (cover : ι → Set ℝ)
    {C : ℝ} (h : ∀ i ∈ I, volume (cover i) ≤ ENNReal.ofReal C) :
    volume (⋃ i ∈ I, cover i) ≤ ENNReal.ofReal (I.card * C) := by
  refine (measure_biUnion_finset_le I cover).trans ((Finset.sum_le_card_nsmul I
    (fun i => volume (cover i)) (ENNReal.ofReal C) h).trans ?_)
  rw [nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]

lemma ray_error {z : Plane → ℝ} {R t x y δ Z B E : ℝ} {p l : Plane}
    (hδ : δ ≤ 1) (hz : |z p| ≤ Z) (hv : |z p - l.2| ≤ B)
    (he : |p.1 - eval l p.2| ≤ E) (ht : |t| ≤ R)
    (hd : dist (x,y) (ray z p t) < δ) :
    |x - eval l y| ≤ δ + δ*Z + (R+1)*B + E := by
  have hx : |x - (p.1+t*z p)| < δ := abs_fst hd
  have hy : |y - (p.2+t)| < δ := abs_snd hd
  have hu : |y-p.2| ≤ R+1 := by
    rw [abs_lt] at hy
    rw [abs_le] at ht ⊢
    constructor <;> linarith
  have ha := mul_le_mul hy.le hz (abs_nonneg _) (le_trans (abs_nonneg _) hy.le)
  have hb := mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)
  rw [← abs_mul, abs_le] at ha hb
  rw [abs_le] at he ⊢
  rw [abs_lt] at hx
  unfold eval at he ⊢
  constructor <;> linarith

namespace Stage

variable {k n : ℕ} (s : Stage k)

def cover (n i : ℕ) (y : ℝ) : Set ℝ :=
  let b := anchor k i
  let j := index b y n
  let r := 10 * dyad j / n
  ⋃ l ∈ prefixes s.S s.A b n j, Icc (eval l y - r) (eval l y + r)

theorem cover_bound (n i : ℕ) (y : ℝ) :
    volume (s.cover n i y) ≤ ENNReal.ofReal (20 * s.S.card / n) := by
  let b := anchor k i
  let j := index b y n
  let F := prefixes s.S s.A b n j
  let r := 10 * dyad j / n
  apply (union_bound F (fun l => Icc (eval l y - r) (eval l y + r)) (C := 2*r) ?_).trans
  · have hc : (F.card:ℝ) ≤ s.S.card * (2:ℝ)^j := by exact_mod_cast prefixes_count s.S s.A b n j
    apply ENNReal.ofReal_le_ofReal
    have := dyad_pos j
    apply (mul_le_mul_of_nonneg_right hc (by unfold r; positivity)).trans
    unfold r dyad
    apply le_of_eq
    rw [← mul_div_assoc, ← mul_div_assoc]
    field_simp
    ring
  intro l _
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_le_ofReal (by linarith)

lemma fits_at_advance (hn : s.Good n) {p : Plane} (hp : p ∈ square) :
    |p.1 - eval (s.refineLine n p) p.2| ≤ dyad (2*n) := by
  obtain ⟨hl,hu⟩ := s.refineLine_fits hn hp
  rw [abs_of_nonneg hl]
  exact hu.trans (div_le_self (dyad_pos _).le (by simp; positivity))

variable {z : Plane → ℝ} {ε t x y : ℝ} {p : Plane}

lemma tracks (hn : s.Good n) (hp : p ∈ square) (ht : t ∈ Icc ε 1)
    (hε : 3/((k:ℝ)+1) ≤ ε) (hd : dist (x,y) (ray z p t) < dyad (2*n)) :
    y ∈ Icc (start k p) (start k p+1) ∧ y ∈ Icc (-1:ℝ) 3 := by
  have H : |y-(p.2+t)| < dyad (2*n) := abs_snd hd
  rw [abs_lt] at H
  have h := start_bounds k hp
  have he : 0 < ε := lt_of_lt_of_le (by positivity) hε
  have hu := dyad_one (2*n)
  have hl := hn.fine
  rw [show 3/((k:ℝ)+1) = 2/((k:ℝ)+1) + 1/((k:ℝ)+1) by ring] at hε
  constructor <;> constructor <;> linarith [ht.1,ht.2,h.1,h.2,hp.2.1,hp.2.2]

lemma horizontal_error (hn : s.Good n) (hp : p ∈ square) (hz : |z p| ≤ 2)
    (hv : |z p - (s.advance hn).velocity p| ≤ 2 * dyad (2*n))
    (ht : t ∈ Icc ε 1) (hε : 0 ≤ ε) (hd : dist (x,y) (ray z p t) < dyad (2*n)) :
    |x - eval (s.refineLine n p) y| ≤ 8 * dyad (2*n) := by
  have ht' : |t| ≤ 1 := by rw [abs_of_nonneg (hε.trans ht.1)]; exact ht.2
  have H := ray_error (dyad_one (2*n)) hz hv (s.fits_at_advance hn hp) ht' hd
  exact H.trans (by linarith)

theorem in_cover (hn : s.Good n) (hp : p ∈ square)
    (hy : y ∈ Icc (start k p) (start k p+1))
    (hx : |x - eval (s.refineLine n p) y| ≤ 8 * dyad (2*n)) :
    x ∈ s.cover n (bucket k p) y := by
  let j := index (start k p) y n
  let l := sweep s.A (start k p) n p (s.f p) j
  refine mem_iUnion₂.mpr ⟨l,sweep_mem (s.mem p hp) _ _ _ p j,?_⟩
  have hl : |eval (s.refineLine n p) y - eval l y| ≤ 2 * dyad j / n :=
    near_prefix s.pos s.le hn.pos hy p (s.f p)
  have hj : j ≤ n := (index_bounds hn.pos hy).1
  have hu := hn.mesh.trans (div_le_div_of_nonneg_right (dyad_strict.antitone hj)
    (Nat.cast_nonneg _))
  have hh := abs_sub_le x (eval (s.refineLine n p) y) (eval l y)
  suffices H : |x - eval l y| ≤ 10 * dyad j / n by
    rw [abs_le] at H
    change x ∈ Icc (eval l y - 10 * dyad j / n) (eval l y + 10 * dyad j / n)
    constructor <;> linarith
  rw [mul_div_assoc] at hl ⊢
  linarith

end Stage

end TruthMines.Results.NikodymNeighborhoods
