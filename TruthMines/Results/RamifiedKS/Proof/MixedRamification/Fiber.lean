module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Projection

/-!
# A finite fibre for the projective equations of an analytic graph

The same source point is used for every pair of target coordinates.
All homogeneous charts are kept, including those where a chosen
denominator might vanish.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace Graph

open Finset Filter Asymptotics Metric
open scoped Topology

variable {n : ℕ} {I K T B : Type} [Fintype I] [Fintype K]

def Separates (Q : Coordinates K B) : Prop :=
  ∀ b b' r, r ≠ (0:ℂ) → Q.val b = r • Q.val b' → b = b'

theorem finite_ratios {Q : Coordinates K B} (hQ : Separates Q)
    {S : Set B} (p : K → K → Polynomial ℂ) (hp : ∀ j k, p j k ≠ 0)
    (he : ∀ t ∈ S, ∀ j k, Q.val t k ≠ 0 → (p j k).IsRoot (Q.val t j / Q.val t k)) :
    S.Finite := by
  let U (k : K) := {t ∈ S | Q.val t k ≠ 0}
  have hu (k : K) : (U k).Finite := by
    let f (t : B) (j : K) := Q.val t j / Q.val t k
    let Z (j : K) := {z | (p j k).IsRoot z}
    apply Set.Finite.of_injOn (f := f) (t := {v | ∀ j, v j ∈ Z j})
    · exact fun t ht j => he t ht.1 j k ht.2
    · intro b hb b' hb' h
      apply hQ b b' (Q.val b k / Q.val b' k) (div_ne_zero hb.2 hb'.2)
      funext j
      have e : Q.val b j / Q.val b k = Q.val b' j / Q.val b' k := congrFun h j
      rw [div_eq_div_iff hb.2 hb'.2] at e
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hb'.2, e, mul_comm]
    · exact Set.Finite.pi' (fun j => Polynomial.finite_setOfPred_isRoot (hp j k))
  apply (Set.finite_iUnion hu).subset
  intro t ht
  by_contra h
  have hz : Q.val t = 0 := by
    funext k
    exact Classical.byContradiction fun hk => h (Set.mem_iUnion.mpr ⟨k,ht,hk⟩)
  have h₁ := Q.unit t
  rw [hz,norm_zero] at h₁
  exact zero_ne_one h₁

variable {P : Coordinates I T} {Q : Coordinates K B} {a : Fin n → I} {o : I}

/-- An assignment of possible target points satisfies every relation
of the displayed bidegrees that holds along the parametrization. -/
def Satisfies (P : Coordinates I T) (Q : Coordinates K B) (a : Fin n → I) (o : I)
    (f : T → B) (S : T → Set B) : Prop :=
  ∀ (d : ℕ) (j k : K) (c : Exps n d → ℂ),
    (∀ t, ∑ e, c e * biMon a o j k e (P.val t) (Q.val (f t)) = 0) →
    ∀ t b, b ∈ S t → ∑ e, c e * biMon a o j k e (P.val t) (Q.val b) = 0

def Coordinates.pull (Q : Coordinates K B) (f : T → B) : Coordinates K T :=
  ⟨Q.val ∘ f, fun t => Q.unit (f t)⟩

theorem finite_fiber {π : Chart n → T} {f : T → B} {S : T → Set B}
    (hc : CompactParameter π) (hp : Holomorphic P π) (hq : Holomorphic (Q.pull f) π)
    (ha : Projects P a o) (hQ : Separates Q) (hS : Satisfies P Q a o f S) :
    ∃ t, (S t).Finite := by
  classical
  obtain ⟨A⟩ := compact_cover hp hq hc
  obtain ⟨d,hd⟩ := large_degree A.centres.card n
  choose c hn he using fun j k => relation_power a o j k A hd
  choose l hl using fun j k => coefficient_ne (hn j k)
  obtain ⟨t,ht,good⟩ := ha.avoid (fun u : K × K => coefficient (c u.1 u.2) (l u.1 u.2))
    (fun u => hl u.1 u.2)
  refine ⟨t,finite_ratios hQ (fun j k => specialize (c j k) (affine a o (P.val t)))
    (fun j k => specialize_ne (good (j,k))) ?_⟩
  intro b hb j k hy
  exact specialize_root a o j k _ _ ht hy (hS d j k (c j k) (he j k) t b hb)

end Graph

end

end TruthMines.MixedRamification
