module

public import TruthMines.CircleFillingArea.SquareBudget
public import TruthMines.CircleFillingArea.DiskCost
public import TruthMines.CircleFillingArea.Polygon
import Mathlib.Tactic.Abel

/-!
# Changing the sampled boundary of a square filling

We can push all vertices through a short map, or join two short polygonal
loops by a grid whose width is controlled by their uniform distance.
-/

@[expose] public noncomputable section

open Finset Set Real

namespace TruthMines.CircleFillingArea.Rectangles

open Grid

variable {X Y : Type*}

def push (f : X → Y) : Chain X →+ Chain Y where
  toFun z W := z (fun a b ↦ W (f a) (f b))
  map_zero' := rfl
  map_add' _ _ := rfl

def Quad.map (f : X → Y) (q : Quad X) : Quad Y := ⟨f q.a, f q.b, f q.c, f q.d⟩

lemma push_rim (f : X → Y) (q : Quad X) : push f q.rim = (q.map f).rim := rfl

lemma push_samples (f : X → Y) (c : ℝ → X) (n : ℕ) :
    push f (samples c n) = samples (f ∘ c) n := by
  simp only [samples, path, map_sum]
  rfl

lemma Fills.map [PseudoMetricSpace X] [PseudoMetricSpace Y] {δ r : ℝ}
    {z : Chain X} (h : Fills δ z r) (f : X → Y)
    (hf : ∀ a b, dist a b ≤ δ → dist (f a) (f b) ≤ δ) : Fills δ (push f z) r := by
  obtain ⟨N, Q, hQ, rfl, hc⟩ := h
  refine ⟨N, fun i ↦ (Q i).map f, fun i ↦ ?_, ?_, hc⟩
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := hQ i
    exact ⟨hf _ _ h₁, hf _ _ h₂, hf _ _ h₃, hf _ _ h₄⟩
  · simp only [map_sum, push_rim]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma Fills.collar (p q : ℕ → E) {m n : ℕ} (hn : 0 < n) {δ : ℝ}
    (hp : ∀ i < m, dist (p i) (p (i+1)) ≤ δ)
    (hq : ∀ i < m, dist (q i) (q (i+1)) ≤ δ)
    (hp' : p m = p 0) (hq' : q m = q 0)
    (hc : ∀ i ≤ m, dist (p i) (q i) ≤ n * δ) :
    Fills δ (path p m - path q m) (m * (n : ℝ) * δ ^ 2) := by
  let f (i j : ℕ) := line (p i) (q i) (coord n j)
  have he : f m = f 0 := by simp [f, hp', hq']
  have hx (i : ℕ) (hi : i < m) (j : ℕ) (hj : j ≤ n) : dist (f i j) (f (i+1) j) ≤ δ := by
    rw [dist_eq_norm]
    exact line_bound (by rw [← dist_eq_norm]; exact hp i hi)
      (by rw [← dist_eq_norm]; exact hq i hi) (coord_mem hj)
  have hy (i : ℕ) (hi : i ≤ m) (j : ℕ) (_ : j < n) : dist (f i j) (f i (j+1)) ≤ δ := by
    exact line_step hn j (by rw [← dist_eq_norm, dist_comm]; exact hc i hi)
  have hg := Fills.grid f m n hx hy
  rw [he, sub_right_comm, add_sub_cancel_right] at hg
  simpa only [f, coord_zero, coord_self hn, line_start, line_end] using hg

lemma Affordable.sum {I : Type*} (S : Finset I) (z : I → Chain E) (r : I → ℝ)
    (h : ∀ i ∈ S, Affordable (z i) (r i)) : Affordable (∑ i ∈ S, z i) (∑ i ∈ S, r i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (Affordable.zero : Affordable (0 : Chain E) 0)
  | @insert a S ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi ↦ h i (mem_insert_of_mem hi))

variable {ι : Type*} [Fintype ι] {γ : ℝ → ι → ℝ} {k : ℕ}

theorem affordable_of_triangles {N : ℕ} (T : Fin N → Triangle (ι → ℝ))
    (h : ∀ W : (ι → ℝ) → (ι → ℝ) → ℝ, (∀ x y, W x y = -W y x) →
      ∑ i, (T i).boundary W = action W γ k) :
    Affordable (samples γ k) (π / 4 * ∑ i, (T i).cost) := by
  have he : samples γ k = ∑ i, tri (T i).a (T i).b (T i).c := by
    ext W
    rw [samples_apply, ← h _ (fun x y ↦ by rw [edge_rev x y]; rfl), Finset.sum_apply]
    apply sum_congr rfl
    intro i _
    simp only [Triangle.boundary, tri, Pi.sub_apply, Pi.add_apply,
      edge_rev (T i).c (T i).a, Pi.neg_apply, sub_eq_add_neg]
  rw [he, Finset.mul_sum]
  exact Affordable.sum _ _ _ fun i _ ↦ (squareBudget _).triangle (T i)

lemma refine_samples (hp : Polygonal γ k) {n : ℕ} (hn : 0 < n) :
    refineChain n (samples γ k) = samples γ (k * n) := by
  rw [← samples_arcs _ _ hn, samples, path, map_sum]
  apply sum_congr rfl
  intro i hi
  obtain ⟨v, hv⟩ := hp ⟨i, mem_range.mp hi⟩
  have he : γ (coord k (i+1)) = γ (coord k i) + v := by
    simpa [arc, coord] using hv 1 (by simp)
  rw [refine_edge, he, segment, line_add]
  ext W
  rw [samples_apply, samples_apply]
  exact action_congr _ _ fun t ht ↦ (hv t ht).symm

end TruthMines.CircleFillingArea.Rectangles
