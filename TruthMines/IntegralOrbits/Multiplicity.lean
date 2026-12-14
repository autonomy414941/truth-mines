import TruthMines.RationalTwists.Results
import Mathlib.Algebra.MvPolynomial.SchwartzZippel

/-!
# Bounding the number of primitive representatives of one twist

Outside a fixed bounded set and the exceptional fibres, the Cartesian
square of the cover values is contained in the zero locus of one
fixed nonzero bivariate polynomial. Schwartz–Zippel bounds the size
of this set uniformly in the squareclass.
-/

open Filter Polynomial Real Finset PolynomialPowerFree
open scoped Classical Topology

noncomputable section

namespace IntegralOrbits

open RationalTwists

private lemma cartesian {P : MvPolynomial Bool ℚ} (hP : P ≠ 0) (s : Finset ℚ)
    (h : ∀ x ∈ s, ∀ y ∈ s, MvPolynomial.aeval (duo x y) P = 0) :
    #s ≤ P.totalDegree := by
  let e := Fintype.equivFin Bool
  let Q := MvPolynomial.rename e P
  have hQ : Q ≠ 0 := (MvPolynomial.rename_injective _ e.injective).ne hP |>.trans_eq (map_zero _)
  let t := Fintype.piFinset (fun _ : Fin (Fintype.card Bool) => s)
  have he : t.filter (fun f => MvPolynomial.eval f Q = 0) = t := by
    apply filter_true_of_mem
    intro f hf
    have hu := Fintype.mem_piFinset.mp hf
    have hz := h _ (hu (e true)) _ (hu (e false))
    rw [MvPolynomial.aeval_eq_eval] at hz
    rw [show Q = _ from rfl,MvPolynomial.eval_rename,
      show f ∘ e = duo (f (e true)) (f (e false)) by funext b; cases b <;> rfl]
    exact hz
  rcases Nat.eq_zero_or_pos #s with h₀|hs
  · rw [h₀]; exact Nat.zero_le _
  have hz := MvPolynomial.schwartz_zippel_totalDegree hQ s
  rw [he,show #t = #s ^ Fintype.card Bool from Fintype.card_piFinset_const s _,Nat.cast_pow,div_self (by positivity),
    le_div_iff₀ (by positivity),one_mul] at hz
  exact (show #s ≤ Q.totalDegree by exact_mod_cast hz).trans (MvPolynomial.totalDegree_rename_le _ _)

def represents (F : ℤ[X]) (n : ℕ) (d : ℤ) (p : Point) :=
  prim p ∧ ∃ y : ℕ, form F n p = d * (y:ℤ)^2

variable {F : ℤ[X]} {n : ℕ}

theorem uniform (hf : Simple F) (hn : F.natDegree ≤ n) (hu : n ≤ F.natDegree+1)
    (h6 : 6 ≤ n) : ∃ M : ℝ, 0 < M ∧ ∀ d : ℤ, Bound (represents F n d) M := by
  obtain ⟨f⟩ := Simple.cover hf
  obtain ⟨P,hP,L,h⟩ := dependence f hn hu h6
  obtain ⟨K,hK,hk⟩ := exceptions f
  have hl : Bound (fun p => ht p ≤ L) #(square L) :=
    Bound.of_subset (fun p hp => mem_square.mpr hp) le_rfl
  let A := (P.totalDegree : ℝ) * f.P.natDegree
  refine ⟨A+(#(square L)+K),by unfold A; positivity,?_⟩
  intro d
  have hr : Bound (fun p => regular f p ∧ L < ht p ∧ represents F n d p) A := by
    intro s hs
    let V := s.image (coverValue f)
    have hv : #V ≤ P.totalDegree := by
      apply cartesian hP
      intro x hx y hy
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
      obtain ⟨hp,hl,_,u,he⟩ := hs p hp
      obtain ⟨hq,_,_,v,he'⟩ := hs q hq
      have hh := h p q hp hq (linked_of_twist he he') hl
      rw [show coverValue f ∘ duo p q = duo (coverValue f p) (coverValue f q) by
        funext b; cases b <;> rfl] at hh
      exact hh
    have hc (z : ℚ) (_ : z ∈ V) :
        Bound (fun p => prim p ∧ coverValue f p = z) f.P.natDegree :=
      fun t ht => Nat.cast_le.mpr (cover_fibres f z t ht)
    apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hv)
      (Nat.cast_nonneg f.P.natDegree))
    exact Bound.uniform hc s fun p hp => ⟨_,mem_image_of_mem _ hp,(hs p hp).1.1,rfl⟩
  apply (hr.or (hl.or hk)).mono
  intro p hp
  rcases le_or_gt (ht p) L with h₀|h₀
  · exact Or.inr (Or.inl h₀)
  by_cases hm : marked f p = 0
  · exact Or.inr (Or.inr ⟨hp.1,hm⟩)
  exact Or.inl ⟨⟨hp.1,hm⟩,h₀,hp⟩

end IntegralOrbits
