module

public import TruthMines.Results.PowerTwists.Parameters
public import TruthMines.Results.PowerTwists.Windows
public import TruthMines.Results.PowerTwists.Dimensions
public import TruthMines.Results.PowerTwists.Multiplicity

/-!
# From disjoint boxes to many distinct twist labels
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.BinaryForms TruthMines.Core.NumberTheory.PowerFree.FiniteCounting
open scoped Classical Topology

noncomputable section

namespace PowerTwists

open RationalTwists

variable {F : ℤ[X]} {m K : ℕ} {t : Fin m → ℕ} {x : Option (Fin m) → ℕ}

private lemma lower_height (h : x ∈ window K (sides t)) :
    ht (argument x) ≤ (K:ℝ)^grade place t := by
  have hh := (mem_window.mp h).1.1
  simp only [ht,argument,Int.cast_natCast,Nat.abs_cast,max_le_iff]
  constructor
  · exact_mod_cast (show x none ≤ K^grade place t from (hh none).le)
  suffices hh' : denom (x ∘ some) ≤ K^grade place t by exact_mod_cast hh'
  rw [denom,pow_grade]
  exact prod_le_prod fun i _ => Nat.pow_le_pow_left (hh (some i)).le _

private lemma lower_price (F : ℤ[X]) :
    ∃ A : ℝ, 0 < A ∧ ∀ (K : ℕ) (t : Fin m → ℕ) (x : Option (Fin m) → ℕ),
      x ∈ window K (sides t) → (magnitude F (argument x) : ℝ) * extra F.natDegree (x ∘ some)
        ≤ A * (K:ℝ)^grade (expense F.natDegree) t := by
  obtain ⟨A,hA,h⟩ := magnitude_bound F
  have ha := zero_lt_one.trans_le hA
  refine ⟨A,ha,?_⟩
  intro K t x hx
  obtain ⟨hh,hp⟩ := (mem_window.mp hx).1
  have he : extra F.natDegree (x ∘ some) ≤ K^grade (padding F.natDegree) t := by
    rw [extra,pow_grade]
    exact prod_le_prod fun i _ => Nat.pow_le_pow_left (hh (some i)).le _
  rw [grade_expense,pow_add,pow_mul,← mul_assoc]
  apply mul_le_mul _ (Nat.cast_le.mpr he |>.trans_eq (Nat.cast_pow ..)) (by positivity) (by positivity)
  exact (h _ (primitive_argument hp)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ht_nonneg _) (lower_height hx) _) ha.le)

theorem lower_count (hm : 0 < m) (hf : Simple F) (hF : F.Monic)
    (hg : F.natDegree + m + m.gcd F.natDegree < m*F.natDegree) :
    ∃ A M Z : ℝ, 0 < A ∧ 0 < M ∧ ∀ (K T : ℕ), 1 < K → ∀ S : Finset (Fin m → ℕ),
      (∀ t ∈ S, grade (expense F.natDegree) t = T) →
      (∑ t ∈ S, (#(window K (sides t)):ℝ)) ≤
        #(labels F m (A * (K:ℝ)^T)) * M + Z := by
  obtain ⟨f⟩ := Simple.cover hf
  obtain ⟨M,hM,hu⟩ := multiplicity f hm hF hg
  obtain ⟨A,hA,h⟩ := lower_price (m := m) F
  have hz := finite_zeros hF.ne_zero le_rfl
  refine ⟨A,M,#hz.toFinset,hA,hM,?_⟩
  intro K T hK S hS
  let D := A * (K:ℝ)^T
  let U := S.biUnion fun t => window K (sides t)
  have he : #U = ∑ t ∈ S, #(window K (sides t)) := by
    apply card_biUnion
    intro t _ u _ hne
    apply disjoint_left.mpr
    intro x hx hy
    have hh := windows_disjoint hK hx hy
    exact hne (funext fun i => congrFun hh (some i))
  have hs (x : Option (Fin m) → ℕ) (hx : x ∈ U) : Squarefree (∏ i, x i) := by
    obtain ⟨_,_,h⟩ := mem_biUnion.mp hx
    exact (mem_window.mp h).1.2
  have hi : Set.InjOn (argument (m := m)) ↑U := argument_inj.mono (fun x hx => hs x hx)
  rw [← Nat.cast_sum,← he,← card_image_of_injOn hi]
  have hb (d : ℕ) (hd : d ∈ labels F m D) : Bound (represents F m d) M :=
    hu d (mem_labels.mp hd).2.1
  have hn : Bound (fun p => prim p ∧ form F F.natDegree p = 0) #hz.toFinset :=
    Bound.of_subset (fun p hp => (Set.Finite.mem_toFinset _).mpr hp) le_rfl
  apply (Bound.uniform hb).or hn
  intro p hp
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  have hx' := hs x hx
  have hp := primitive_argument hx'
  by_cases hv : magnitude F (argument x) = 0
  · exact Or.inr ⟨hp,Int.natAbs_eq_zero.mp hv⟩
  obtain ⟨t,ht,hw⟩ := mem_biUnion.mp hx
  have he := h K t x hw
  rw [hS t ht] at he
  exact Or.inl (small_value hm hp (fun i => factors_pos hx' (some i))
    (by simp [argument,Function.comp_def]) hv he)

end PowerTwists
