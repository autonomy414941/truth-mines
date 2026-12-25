module

public import TruthMines.Results.TriangulatedCycle.Statement
import TruthMines.Results.TriangulatedCycle.Local
import TruthMines.Results.TriangulatedCycle.Representatives
import Mathlib.Tactic.Ring

/-!
# A vertex density bound for triangulated fillings of cycles

For a filling of an m-cycle in which every walk between boundary
points has length at least 12k/m times their cycle distance, prove
5V ≥ 91k² whenever 12k ≤ m. In particular for isometric fillings
take k = ⌊m/12⌋. This gives a leading constant 91/720 > 1/8.
-/

noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.TriangulatedCycle

variable {V F : Type*} [Fintype F] {m k t : ℕ} {K : Filling V F m}

private def delta (H : V → ℤ) (r : Triangle V) : Vector2 :=
  (H r.b - H r.a, H r.c - H r.a)

private theorem delta_mem {H : V → ℤ} (h : Short K.graph 1 H) (i : F) :
    delta H (K.face i) ∈ options := by
  obtain ⟨ha,hb,hc⟩ := K.sides i
  have := h ha
  have := h ha.symm
  have := h hb
  have := h hb.symm
  have := h hc
  have := h hc.symm
  simp only [delta, options, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
  omega

private theorem delta_opp (k : ℕ) (H : V → ℤ) (r : Triangle V) :
    delta (opposite k H) r = rev (delta H r) := by
  simp only [delta, opposite, rev, Prod.mk.injEq]
  omega

private theorem jac_mix (A B C D : V → ℤ) (r : Triangle V) :
    (jac A (mix B C D) r).natAbs = row (delta A r) (delta B r) (delta C r) (delta D r) := by
  simp only [delta, jac, mix, row]
  congr 1
  ring

variable {A B C D E L : V → ℤ}

private theorem local_sum (G : Finset F) (k : ℕ)
    (a : Short K.graph 1 A) (b : Short K.graph 1 B) (c : Short K.graph 1 C)
    (d : Short K.graph 1 D) (e : Short K.graph 1 E) (l : Short K.graph 1 L) :
    projection K G A (mix B L D) +
    projection K G B (mix C (opposite k A) E) +
    projection K G C (mix D (opposite k B) L) +
    projection K G D (mix E (opposite k C) (opposite k A)) +
    projection K G E (mix L (opposite k D) (opposite k B)) +
    projection K G L (mix (opposite k A) (opposite k E) (opposite k C)) ≤ 48 * #G := by
  simp only [projection, ← sum_add_distrib, jac_mix, delta_opp]
  rw [Nat.mul_comm, ← smul_eq_mul]
  apply sum_le_card_nsmul
  intro i _
  exact score_bound (delta_mem a i) (delta_mem b i) (delta_mem c i)
    (delta_mem d i) (delta_mem e i) (delta_mem l i)

variable [Fintype V] {G : Finset F} {Z : Finset V}

private theorem project_le (hm : 0 < m) (hk : 12*k ≤ m) (ht : t ≤ 6*k)
    (hG : Covers K G Z)
    (ha : Trace K k 1 A (tooth k t)) (hb : Trace K k 1 B (tooth k (t+k)))
    (hc : Trace K k 1 C (tooth k (t+5*k))) (hd : Trace K k 1 D (tooth k (t+3*k))) :
    308*k^2 ≤ projection K G A (mix B C D) + 52 * #Z := by
  have h := area_transfer hm hk ht ha (hb.mix hc hd) hG
  rw [mix_sweep, ← Nat.mul_assoc] at h
  exact h

private theorem combine (hm : 0 < m) (hk : 12*k ≤ m)
    (a : Trace K k 1 A (tooth k 0)) (b : Trace K k 1 B (tooth k k))
    (c : Trace K k 1 C (tooth k (2*k))) (d : Trace K k 1 D (tooth k (3*k)))
    (e : Trace K k 1 E (tooth k (4*k))) (l : Trace K k 1 L (tooth k (5*k))) :
    91*k^2 ≤ 5*Fintype.card V := by
  obtain ⟨G,Z,hG,hZ,hcard⟩ := select hm hk a d
  have h₀ := project_le hm hk (by omega) hG a (by simpa using b)
    (by simpa using l) (by simpa using d)
  have h₁ := project_le hm hk (by omega) hG b
    (by rw [show k+k = 2*k by omega]; exact c)
    (by rw [show k+5*k = 0+6*k by omega]; exact a.opposite hm (by omega))
    (by rw [show k+3*k = 4*k by omega]; exact e)
  have h₂ := project_le hm hk (by omega) hG c
    (by rw [show 2*k+k = 3*k by omega]; exact d)
    (by rw [show 2*k+5*k = k+6*k by omega]; exact b.opposite hm (by omega))
    (by rw [show 2*k+3*k = 5*k by omega]; exact l)
  have h₃ := project_le hm hk (by omega) hG d
    (by rw [show 3*k+k = 4*k by omega]; exact e)
    (by rw [show 3*k+5*k = 2*k+6*k by omega]; exact c.opposite hm (by omega))
    (by rw [show 3*k+3*k = 0+6*k by omega]; exact a.opposite hm (by omega))
  have h₄ := project_le hm hk (by omega) hG e
    (by rw [show 4*k+k = 5*k by omega]; exact l)
    (by rw [show 4*k+5*k = 3*k+6*k by omega]; exact d.opposite hm (by omega))
    (by rw [show 4*k+3*k = k+6*k by omega]; exact b.opposite hm (by omega))
  have h₅ := project_le hm hk (by omega) hG l
    (by rw [show 5*k+k = 0+6*k by omega]; exact a.opposite hm (by omega))
    (by rw [show 5*k+5*k = 4*k+6*k by omega]; exact e.opposite hm (by omega))
    (by rw [show 5*k+3*k = 2*k+6*k by omega]; exact c.opposite hm (by omega))
  have hall := local_sum G k a.short b.short c.short d.short e.short l.short
  omega

/-- Finite form. No restriction on genus, orientability or the links of vertices. -/
public theorem vertex_bound.{u, v} : Claim.vertex_bound.{u, v} := by
  intro V F _ _ m k K hk hK
  by_cases hm : 0 < m
  · obtain ⟨A,a⟩ := K.height hm hK (t := 0) (by omega)
    obtain ⟨B,b⟩ := K.height hm hK (t := k) (by omega)
    obtain ⟨C,c⟩ := K.height hm hK (t := 2*k) (by omega)
    obtain ⟨D,d⟩ := K.height hm hK (t := 3*k) (by omega)
    obtain ⟨E,e⟩ := K.height hm hK (t := 4*k) (by omega)
    obtain ⟨L,l⟩ := K.height hm hK (t := 5*k) (by omega)
    exact combine hm hk a b c d e l
  · simp [show k = 0 by omega]

end TruthMines.Results.TriangulatedCycle
