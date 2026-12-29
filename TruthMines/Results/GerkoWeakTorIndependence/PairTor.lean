module

public import TruthMines.Results.GerkoWeakTorIndependence.Resolution

@[expose] public noncomputable section

namespace TruthMines.Results.GerkoWeakTorIndependence

open TruthMines.Core.RingTheory.PeriodicResolution

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open HomologicalComplex
open scoped TensorProduct

def zB : B := Ideal.Quotient.mk (Ideal.span ({y} : Set R)) z

theorem x_act_zB : x • zB = 0 := by
  change Ideal.Quotient.mk (Ideal.span ({y} : Set R)) (x*z)=0
  rw [z_ann_relation,Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton'.2 ⟨z,mul_comm _ _⟩

theorem zB_not_range_x (b : B) : x • b ≠ zB := by
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective b
  intro h
  change Ideal.Quotient.mk (Ideal.span ({y} : Set R)) (x*r) =
    Ideal.Quotient.mk (Ideal.span ({y} : Set R)) z at h
  have hm : x*r-z ∈ Ideal.span ({y} : Set R) :=
    Ideal.Quotient.eq.1 h
  obtain ⟨t,ht⟩ := Ideal.mem_span_singleton'.1 hm
  rw [mul_comm t y,mkR_surj t,mkR_surj r,y_mul,x_mul] at ht
  have hh := congrArg (fun q : R => q.snd.fst) ht
  change (0:F)=0-1 at hh
  norm_num at hh

theorem pair_tor_nonzero (n : ℕ) :
    ¬ IsZero (((CategoryTheory.Tor (ModuleCat R) (n+1)).obj B).obj A) := by
  intro h
  obtain ⟨b,hb⟩ := (tor_isZero_iff B x x_sq ann_x n).1 h zB x_act_zB
  exact zB_not_range_x b hb

end TruthMines.Results.GerkoWeakTorIndependence
