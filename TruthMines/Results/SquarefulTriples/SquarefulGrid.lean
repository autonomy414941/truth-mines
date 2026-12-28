module

public import TruthMines.Results.SquarefulTriples.HyperbolaEstimate
public import TruthMines.Results.SquarefulTriples.Squareful

/-!
# Squareful numbers as the primitive part of the hyperbola grid

In the factorization n = x² y³, require y to be squarefree. This both
ensures uniqueness and permits a sieve by square divisors of y.
-/

open Filter Finset Real Topology

@[expose] public noncomputable section

namespace SquarefulTriples.Hyperbola

open scoped Classical in
def pop (P : ℕ → Prop) (t : ℝ) := (segment t).filter P

def total (P : ℕ → Prop) (t : ℝ) : ℝ := #(pop P t)

def multiple (d n : ℕ) := d ∣ n ∧ Squareful n

variable {n d x y : ℕ} {P : ℕ → Prop} {t : ℝ}

lemma mem_pop : n ∈ pop P t ↔ (0 < n ∧ (n:ℝ) ≤ t) ∧ P n := by
  classical
  simp [pop,mem_segment]

lemma total_nonneg (P : ℕ → Prop) (t : ℝ) : 0 ≤ total P t := by unfold total; positivity

lemma total_small (P : ℕ → Prop) (ht : t < 1) : total P t = 0 := by
  suffices h : pop P t = ∅ by simp [total,h]
  apply eq_empty_of_forall_notMem
  intro n hn
  obtain ⟨⟨hp,hl⟩,_⟩ := mem_pop.mp hn
  exact ht.not_ge ((show (1:ℝ) ≤ n by exact_mod_cast hp).trans hl)

lemma part_cube (hx : 0 < x) (hy : Squarefree y) :
    part (x^2*y^3) = y ∧ root (x^2*y^3) = x*y :=
  identify hy (Nat.mul_pos hx (Nat.pos_of_ne_zero hy.ne_zero)) (by ring)

lemma squarefree_root (_hn : 0 < n) : Squarefree n ↔ root n = 1 := by
  refine ⟨fun h => (identify h one_pos (by simp : n*1^2 = n)).2,fun h => ?_⟩
  have he := split n
  rw [h,one_pow,mul_one] at he
  exact he ▸ part_squarefree n

lemma divides_root (hn : 0 < n) (hd : 0 < d) : d ∣ root n ↔ d^2 ∣ n := by
  constructor
  · intro hh
    conv_rhs => rw [← split n]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hh _) _
  · rintro ⟨k,rfl⟩
    have hk : 0 < k := Nat.pos_of_mul_pos_left hn
    have he : part k*(d*root k)^2 = d^2*k := by
      calc
        _ = d^2*(part k*root k^2) := by ring
        _ = _ := by rw [split]
    rw [(identify (part_squarefree k) (Nat.mul_pos hd (root_pos hk)) he).2]
    exact dvd_mul_right _ _

def primitive (t : ℝ) := (grid t).filter fun a => root a.2 = 1

lemma mem_primitive {a : ℕ × ℕ} (ht : 0 ≤ t) :
    a ∈ primitive t ↔
      (0 < a.1 ∧ 0 < a.2 ∧ (a.1:ℝ)^2 * (a.2:ℝ)^3 ≤ t) ∧ Squarefree a.2 := by
  rw [primitive,mem_filter,mem_grid ht]
  exact and_congr_right (fun h => (squarefree_root h.2.1).symm)

lemma card_primitive (ht : 0 ≤ t) : #(primitive t) = #(pop (multiple 1) t) := by
  refine card_bij (fun a _ => a.1^2*a.2^3) ?_ ?_ ?_
  · intro a ha
    obtain ⟨⟨hx,hy,hu⟩,hs⟩ := (mem_primitive ht).mp ha
    have hp := Nat.mul_pos (pow_pos hx 2) (pow_pos hy 3)
    refine mem_pop.mpr ⟨⟨hp,by exact_mod_cast hu⟩,one_dvd _,?_⟩
    have he : a.2*(a.1*a.2)^2 = a.1^2*a.2^3 := by ring
    rw [← he,squareful_iff hs (Nat.mul_pos hx hy)]
    exact dvd_mul_left _ _
  · intro a ha b hb he
    obtain ⟨⟨hx,hy,_⟩,hs⟩ := (mem_primitive ht).mp ha
    obtain ⟨⟨hx',_,_⟩,hs'⟩ := (mem_primitive ht).mp hb
    have hl := part_cube hx hs
    rw [he,(part_cube hx' hs').1,(part_cube hx' hs').2] at hl
    have hr := hl.2
    rw [hl.1] at hr
    exact Prod.ext (Nat.eq_of_mul_eq_mul_right hy hr.symm) hl.1.symm
  · intro n hn
    obtain ⟨⟨hp,hl⟩,_,hs⟩ := mem_pop.mp hn
    obtain ⟨x,hx⟩ := part_dvd_root hp hs
    have hx' : 0 < x := Nat.pos_of_mul_pos_left (hx ▸ root_pos hp : 0 < part n*x)
    have he : x^2*(part n)^3 = n := by
      calc
        _ = part n*(part n*x)^2 := by ring
        _ = _ := by rw [← hx,split]
    have hu : (x:ℝ)^2 * (part n:ℝ)^3 ≤ t := by
      rw [← Nat.cast_pow,← Nat.cast_pow,← Nat.cast_mul,he]; exact hl
    exact ⟨(x,part n),(mem_primitive ht).mpr ⟨⟨hx',part_pos _,hu⟩,part_squarefree n⟩,he⟩

end SquarefulTriples.Hyperbola
