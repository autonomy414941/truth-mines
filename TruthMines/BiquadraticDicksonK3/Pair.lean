module

public import TruthMines.BiquadraticDicksonK3.DoublePlane
public import TruthMines.BiquadraticDicksonK3.Generators

/-!
# Two-variable rational subfields

Record an embedding of `K(z,s)` by its two images. This identifies the
tower through the two ratios with the tower through the double plane.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

variable {K L : Type*} [Field K] [Field L]

namespace Base

theorem generators {P : Base K → Prop} (h : FieldClosed P)
    (hc : ∀ k, P (ground k)) (hx : P first) (hy : P second) : ∀ u, P u :=
  h.rational ((h.pull RatFunc.C).rational hc hx) hy

theorem hom_ext {i j : Base K →+* L} (h : ∀ k, i (ground k) = j (ground k))
    (hx : i first = j first) (hy : i second = j second) : i = j :=
  RingHom.ext (generators (closed_equal i j) h hx hy)

theorem independent [CharZero K] :
    Independent (ground : K →+* Base K) first second := by
  obtain ⟨d, hd, dx⟩ := ratfunc_deriv (0 : Tangent K) 1
  obtain ⟨D, hD, dy⟩ := ratfunc_deriv d 0
  obtain ⟨E, hE, ey⟩ := ratfunc_deriv (0 : Tangent (RatFunc K)) 1
  refine ⟨D, E, fun c => ?_, fun c => ?_, ?_⟩
  · simp [ground, hD, hd]
  · simp [ground, hE]
  · simp [wedge, first, second, hD, hE, dx, dy, ey]

end Base

structure PairMap (i : K →+* L) (x y : L) where
  hom : Base K →+* L
  constants : ∀ k, hom (Base.ground k) = i k
  first : hom Base.first = x
  second : hom Base.second = y

namespace PairMap

variable {i : K →+* L} {x y : L}

theorem exists_of_independent [CharZero K] (h : Independent i x y) :
    Nonempty (PairMap i x y) := by
  obtain ⟨j, ⟨g⟩⟩ := h.embeddings
  exact ⟨g.hom, fun k => (g.constants _).trans (j.constants k),
    (g.constants _).trans j.variable_eq, g.variable_eq⟩

def ofIndependent [CharZero K] (h : Independent i x y) : PairMap i x y :=
  (exists_of_independent h).some

theorem equal (f g : PairMap i x y) : f.hom = g.hom :=
  Base.hom_ext (fun k => (f.constants k).trans (g.constants k).symm)
    (f.first.trans g.first.symm) (f.second.trans g.second.symm)

theorem fixes (j : PairMap i x y) (f : L →+* L)
    (hc : ∀ k, f (i k) = i k) (hx : f x = x) (hy : f y = y) (u : Base K) :
    f (j.hom u) = j.hom u :=
  Base.generators ((closed_equal f (RingHom.id L)).pull j.hom)
    (fun k => by simp [j.constants, hc]) (by simp [j.first, hx]) (by simp [j.second, hy]) u

end PairMap

namespace Independent

variable [CharZero K] {i : K →+* L} {x y : L} (h : Independent i x y)
include h

theorem pow_ne (c : K) {n : ℕ} (hn : 0 < n) : x ^ n ≠ i c := by
  obtain ⟨j⟩ := h.first
  intro e
  have eq : RatFunc.X ^ n = RatFunc.C c := by
    apply j.hom.injective
    rw [map_pow, j.variable_eq, j.constants, e]
  apply (RatFunc.transcendental_X (K := K)).pow hn
  rw [eq, ← RatFunc.algebraMap_eq_C]
  exact isAlgebraic_algebraMap c

theorem ne_zero : x ≠ 0 := by simpa using h.pow_ne 0 (show 0 < 1 by decide)

theorem fourth_ne : x ^ 4 ≠ 1 := by simpa using h.pow_ne 1 (show 0 < 4 by decide)

end Independent


end TruthMines.BiquadraticDicksonK3
