module

public import TruthMines.Results.CliqueFreeFractional.Order
public import TruthMines.Results.CliqueFreeFractional.Groups

/-!
# Expected costs at the last vertex of an edge or triangle
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.CliqueFreeFractional

variable {V : Type*}

variable {G : SimpleGraph V} {S T U : Finset V} {x y z : V} {d r : ℕ} {p : ℝ}

variable {f : V → ℕ} {a c : ℝ} {m : ℕ}

variable {L : Law (Inside S)} {q : ℝ}

/-- The extra discount q is per common predecessor. -/
structure Trial (G : SimpleGraph V) (f : V → ℕ) (S : Finset V) (p q : ℝ)
    (L : Law (Inside S)) : Prop extends Thin G S p L where
  saving : ∀ y ∈ S, ∀ x ∈ back G f S y,
    L.E (allIn {y,x}) ≤ p^2 * (1 - q * common G f S x y)

theorem ordinary_trial (G : SimpleGraph V) (f : V → ℕ) (S : Finset V)
    (hn : 0 ≤ p) (hp : p ≤ 1) : ∃ L : Law (Inside S), Trial G f S p 0 L := by
  obtain ⟨L,h⟩ := simple_sample G S hn hp
  refine ⟨L,h,fun y hy x hx => ?_⟩
  obtain ⟨hx,e,_⟩ := mem_back.mp hx
  have sub : {y,x} ⊆ S := insert_subset_iff.mpr ⟨hy,singleton_subset_iff.mpr hx⟩
  have cl : G.IsClique (({y,x} : Finset V) : Set V) := by
    rw [coe_insert,coe_singleton,SimpleGraph.isClique_pair]
    exact fun _ => e
  simpa only [card_pair e.ne, zero_mul, sub_zero, mul_one] using h.clique _ sub cl

namespace Trial

theorem degree_avg (h : Trial G f S p q L) (hy : y ∈ S) :
    L.E (fun T => hit y T * degree G f T y) ≤
      p^2 * (degree G f S y - q * triangles G f S y) := by
  have he : L.E (fun T => hit y T * degree G f T y) =
      ∑ x ∈ back G f S y, L.E (allIn {y,x}) := by
    refine Eq.trans (L.congr ?_) (L.sum _ (fun x => allIn {y,x}))
    intro T hT
    rw [back_weight G f hT, mul_sum]
    simp only [allIn_pair]
  rw [he]
  refine (sum_le_sum (h.saving y hy)).trans ?_
  rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ← mul_sum]
  exact le_rfl

private theorem three (h : Trial G f S p q L) (hy : y ∈ S) (hx : x ∈ back G f S y)
    (hz : z ∈ back G f S x ∩ back G f S y) :
    L.E (allIn {y,x,z}) ≤ p^3 := by
  obtain ⟨hx,yx,_⟩ := mem_back.mp hx
  have yz := (mem_back.mp (mem_inter.mp hz).2).2.1
  obtain ⟨hz,xz,_⟩ := mem_back.mp (mem_inter.mp hz).1
  have sub : {y,x,z} ⊆ S := by simp [insert_subset_iff,hy,hx,hz]
  have cl : G.IsClique (({y,x,z} : Finset V) : Set V) := by
    rw [coe_insert,coe_insert,coe_singleton,SimpleGraph.isClique_insert,
      SimpleGraph.isClique_pair]
    refine ⟨fun _ => xz, ?_⟩
    simp [yx,yz]
  have card : #({y,x,z} : Finset V) = 3 := by
    rw [card_insert_of_notMem (by simp [yx.ne,yz.ne]), card_pair xz.ne]
  simpa only [card] using h.clique _ sub cl

theorem triangle_avg (h : Trial G f S p q L) (hy : y ∈ S) :
    L.E (fun T => hit y T * triangles G f T y) ≤ p^3 * triangles G f S y := by
  let W (x z : V) := allIn {y,x,z}
  let C (x : V) := back G f S x ∩ back G f S y
  have he : L.E (fun T => hit y T * triangles G f T y) =
      ∑ x ∈ back G f S y, ∑ z ∈ C x, L.E (W x z) := by
    refine Eq.trans (L.congr (g := fun T =>
      ∑ x ∈ back G f S y, ∑ z ∈ C x, W x z T) ?_) ?_
    · intro T hT
      rw [triangle_weight G f hT]
      simp only [mul_sum, W, C, allIn_three, mul_assoc]
    simp only [L.sum]
  rw [he,triangles,mul_sum]
  apply sum_le_sum
  intro x hx
  refine (sum_le_sum (s := C x) (fun _ hz => h.three hy hx hz)).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_comm]
  exact le_rfl

end Trial

end TruthMines.Results.CliqueFreeFractional
