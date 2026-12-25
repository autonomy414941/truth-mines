module

public import TruthMines.Results.Saari.Calculus

/-!
# Consequences of constant inertia

Virial and energy identities force constant speed and potential. We
derive both differentiated constraints and the conserved quantities
used to choose the place.
-/

@[expose] public section

noncomputable section

open ComplexConjugate Finset

namespace TruthMines.Results.Saari.Frame

variable {E : Type*} [Fintype E]

structure Motion (D : Frame E) (s : Set ℝ) (x u a : ℝ → Plane) : Prop where
  domain : IsOpen s
  interval : Convex ℝ s
  dx : ∀ t ∈ s, DAt x (u t) t
  du : ∀ t ∈ s, DAt u (a t) t
  free : ∀ t ∈ s, D.free (x t)
  law : ∀ t ∈ s, D.law (x t) (a t)
  fixed : ∀ t ∈ s, ∀ r ∈ s, ip (x t) (x t) = ip (x r) (x r)

namespace Motion

variable {D : Frame E} {s : Set ℝ} {x u a : ℝ → Plane}
variable (h : D.Motion s x u a) {t r : ℝ}
include h

lemma tangent (ht : t ∈ s) : ip (x t) (u t) + ip (u t) (x t) = 0 := by
  rw [add_comm]
  exact deriv_zero h.domain ht (fun y hy => h.fixed y hy t ht)
    ((h.dx t ht).inner (h.dx t ht))

lemma virial (ht : t ∈ s) : ip (u t) (u t) = D.potential (x t) := by
  have H := deriv_zero h.domain ht (fun _ hy => h.tangent hy)
    (((h.dx t ht).inner (h.du t ht)).add ((h.du t ht).inner (h.dx t ht)))
  rw [← ip_conj (x t) (a t),(h.law t ht).radial (h.free t ht),map_neg,
    potential_conj] at H
  linear_combination H/2

lemma first (ht : t ∈ s) : D.flux (x t) (u t) = 0 := by
  have H := deriv_eq h.domain ht (fun _ hy => h.virial hy)
    ((h.du t ht).inner (h.du t ht)) (deriv_potential (h.dx t ht) (h.free t ht))
  rw [(h.law t ht).work] at H ⊢
  linear_combination -2 * H

lemma second (ht : t ∈ s) : D.bend (x t) (u t) + ip (a t) (a t) = 0 := by
  have H := deriv_zero h.domain ht (fun _ hy => h.first hy)
    (deriv_flux (h.dx t ht) (h.du t ht) (h.free t ht))
  rw [(h.law t ht).work] at H
  linear_combination -H/2

lemma value (ht : t ∈ s) (hr : r ∈ s) : D.potential (x t) = D.potential (x r) := by
  apply const_on (f := fun y => D.potential (x y)) h.domain h.interval _ ht hr
  intro y hy
  exact (deriv_potential (h.dx y hy) (h.free y hy)).congr_deriv
    (by rw [h.first hy,neg_zero,zero_div])

lemma momentum (ht : t ∈ s) (hr : r ∈ s) : ip (x t) (u t) = ip (x r) (u r) := by
  apply const_on (f := fun y => ip (x y) (u y)) h.domain h.interval _ ht hr
  intro y hy
  exact ((h.dx y hy).inner (h.du y hy)).congr_deriv
    (by rw [h.virial hy,(h.law y hy).radial (h.free y hy),add_neg_cancel])

lemma transverse (ht : t ∈ s) (hr : r ∈ s) :
    sq (det (x t) (u t)) = sq (det (x r) (u r)) := by
  have H := gram (x t) (u t)
  rw [h.fixed t ht r hr,h.virial ht,h.value ht hr,← h.virial hr,h.momentum ht hr,
    gram] at H
  exact (add_left_cancel H).symm

lemma inertia_ne (ht : t ∈ s) (k : E) : ip (x t) (x t) ≠ 0 := by
  intro hz
  obtain ⟨ha,hb⟩ := ip_zero hz
  exact h.free t ht k (by simp [ev,ha,hb])

end Motion
end TruthMines.Results.Saari.Frame
