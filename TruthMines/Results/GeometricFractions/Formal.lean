module

public import TruthMines.Results.GeometricFractions.Rational

/-!
# Algebraic independence for a varying system of formal Riccati equations

Each step can have a different integral scale and a different tuple of
parameters. Only the finite alphabet in each coordinate and infinitely
many distinctions are required. No periodicity is assumed.
-/

@[expose] public section
noncomputable section

namespace TruthMines.GeometricFractions

open Filter Finset
open scoped Polynomial PowerSeries
open scoped Classical Topology

open MvPolynomial

variable {I J K : Type} [Field K] [CharZero K] [Infinite K] {o : Orbit I K}
    {d : I → ℕ} {i : I} {σ : K →+* ℝ}

theorem Track.impossible [Fintype I] (s : Track o d) (hd : Distinct σ o.t)
    (hi : 0 < d i) : False := by
  obtain ⟨n,hp,_,ht⟩ := s.regular.exists
  let e := Finsupp.single i (1 : ℕ)
  let P := s.p n
  have hs : P.support ⊆ {0,e} := by
    intro m hm
    have hh j := inBox_iff.mp hp.2.2 m hm j
    have he (j : I) (hj : j ≠ i) : m j = 0 := by
      by_contra hn
      exact hj (s.unique hd ((Nat.pos_of_ne_zero hn).trans_le (hh j)) hi)
    have h := (hh i).trans_eq (s.degree_one hd hi)
    rw [mem_insert,mem_singleton]
    rcases (show m i = 0 ∨ m i = 1 by omega) with h | h
    · left
      exact Finsupp.ext fun j => by by_cases hj : j = i <;> simp [hj,h,he]
    · right
      exact Finsupp.ext fun j => by by_cases hj : j = i <;> simp [e,hj,h,he]
  have hr : read (o.y n) P = 0 := hp.2.1
  rw [read_eq,sum_subset hs (by
    intro m _ hn
    rw [mem_support_iff,not_not] at hn
    simp [hn]),sum_insert (by simp [e,eq_comm]),sum_singleton] at hr
  apply Orbit.irrational hd n i (max (P.coeff 0).natDegree (P.coeff e).natDegree)
  refine ⟨P.coeff 0,P.coeff e,ht i hi,?_,le_max_left ..,le_max_right ..⟩
  simpa [e,Finsupp.single_apply,ite_pow] using hr

def Orbit.reindex (o : Orbit I K) (f : J → I) : Orbit J K where
  q := o.q
  grow := o.grow
  t n := o.t n ∘ f
  unit n i := o.unit n (f i)
  y n := o.y n ∘ f
  w n := o.w n ∘ f
  scale n := by rw [o.scale]; rfl
  change n i := o.change n (f i)

omit [CharZero K] [Infinite K] in
theorem Distinct.reindex (hd : Distinct σ o.t) {f : J → I} (hf : Function.Injective f) :
    Distinct σ (o.reindex f).t where
  nonneg n i := hd.nonneg n (f i)
  finite i := hd.finite (f i)
  active i := hd.active (f i)
  separate i j h := hd.separate (f i) (f j) (hf.ne h)

private theorem independent_fin {m : ℕ} (a : Orbit (Fin m) K) (hd : Distinct σ a.t) :
    ∀ n P, read (a.y n) P = 0 → P = 0 := by
  induction m with
  | zero =>
    intro n P hp
    have he : P = C (P.coeff 0) := of_degrees_zero fun i => Fin.elim0 i
    rw [he,read_C] at hp
    have hz : P.coeff 0 = 0 := Polynomial.coe_injective K (by simpa using hp)
    rw [he,hz,map_zero]
  | succ m ih =>
    intro n P hp
    by_contra hne
    obtain ⟨d,ht,hi,k,Q,hq⟩ := tight_exists (x := a.y)
      (ih (a.reindex Fin.succ) (hd.reindex (Fin.succ_injective _))) ⟨n,P,hne,hp⟩
    obtain ⟨s⟩ := track_exists ht hq hi
    exact s.impossible hd hi

/-- No nonzero polynomial over K[T] vanishes at any of the formal tuples. -/
theorem Orbit.independent [Fintype I] (hd : Distinct σ o.t) (n : ℕ)
    (P : Form I K) (h : read (o.y n) P = 0) : P = 0 := by
  let e := Fintype.equivFin I
  apply rename_injective e e.injective
  rw [map_zero]
  apply independent_fin (o.reindex e.symm) (hd.reindex e.symm.injective) n
  change eval₂Hom Polynomial.coeToPowerSeries.ringHom (o.y n ∘ e.symm) (rename e P) = 0
  rw [eval₂Hom_rename,Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id]
  exact h

end TruthMines.GeometricFractions
