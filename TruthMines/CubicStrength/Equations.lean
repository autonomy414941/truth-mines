import TruthMines.CubicStrength.Division

/-! Characterization of cubic strength by vanishing subspaces. Even allowing
arbitrary generators of degree at most two cannot reduce the cost below strength. -/

open Finset Module MvPolynomial TruthMines.InseparableSlice

namespace TruthMines.CubicStrength

noncomputable section

variable {ι : Type} {K : Type} [Field K] {p r : ℕ}

theorem eval_one {P : MvPolynomial ι K} (h : P.IsHomogeneous 1) :
    ∃ f : (ι → K) →ₗ[K] K, ∀ x, f x = eval x P := by
  induction h using IsWeightedHomogeneous.induction_on with
  | zero => exact ⟨0,by simp⟩
  | add _ _ _ _ h₁ h₂ =>
    obtain ⟨f,hf⟩ := h₁
    obtain ⟨g,hg⟩ := h₂
    exact ⟨f+g,fun x => by simp [hf,hg]⟩
  | monomial d r hr =>
    have hd : d.degree = 1 := by rw [Finsupp.degree_eq_weight_one]; exact hr
    obtain ⟨j,b,rfl,hb⟩ := peel d hd
    rw [(Finsupp.degree_eq_zero_iff b).mp hb, monomial_add_single, monomial_zero', pow_one]
    exact ⟨r • LinearMap.proj j,fun x => by simp⟩

theorem odd_monomial (a : ι →₀ ℕ) (c : K) (h : a.degree ≤ 2) :
    ∃ f : (ι → K) →ₗ[K] K, ∀ x, f x = eval x (monomial a c) - eval (-x) (monomial a c) := by
  have hc : a.degree = 0 ∨ a.degree = 1 ∨ a.degree = 2 := by omega
  rcases hc with ha | ha | ha
  · rw [(Finsupp.degree_eq_zero_iff a).mp ha, monomial_zero']
    exact ⟨0,by simp⟩
  · obtain ⟨f,hf⟩ := eval_one (isHomogeneous_monomial c ha)
    exact ⟨f+f,fun x => by rw [← hf, ← hf, map_neg, sub_neg_eq_add, LinearMap.add_apply]⟩
  · obtain ⟨j,b,rfl,hb⟩ := peel a ha
    obtain ⟨i,d,rfl,hd⟩ := peel b hb
    rw [(Finsupp.degree_eq_zero_iff d).mp hd, monomial_add_single, monomial_add_single,
      monomial_zero']
    exact ⟨0,by simp⟩

theorem odd_part (G : MvPolynomial ι K) (h : G.totalDegree ≤ 2) :
    ∃ f : (ι → K) →ₗ[K] K, ∀ x, f x = eval x G - eval (-x) G := by
  have he (a) (ha : a ∈ G.support) := odd_monomial a (G.coeff a)
    (show a.degree ≤ 2 from (le_totalDegree ha).trans h)
  choose! f hf using he
  refine ⟨∑ a ∈ G.support, f a, fun x => ?_⟩
  conv_rhs => rw [G.as_sum]
  simp only [map_sum, LinearMap.sum_apply, ← sum_sub_distrib]
  exact sum_congr rfl fun a ha => hf a ha x

variable [Fintype ι]

theorem codim_equations (L : (ι → K) →ₗ[K] (Fin r → K)) : codim L.ker ≤ r := by
  have hd := L.finrank_range_add_finrank_ker
  have hr := L.range.finrank_le
  rw [finrank_pi] at hd
  rw [finrank_pi, Fintype.card_fin] at hr
  unfold codim
  omega

variable [CharP K p] {P : MvPolynomial ι K}

theorem strength_le (hp : 3 < p) (h : P.IsHomogeneous 3)
    (U : Submodule K (ι → K)) (hu : ∀ x ∈ U, eval x P = 0) : strength P ≤ codim U :=
  Nat.sInf_le (s := {r | Splits P r}) (split_of_zero hp h U hu)

theorem minimizing (hp : 3 < p) (h : P.IsHomogeneous 3) : Splits P (strength P) := by
  apply Nat.sInf_mem (s := {r | Splits P r})
  refine ⟨_,split_of_zero hp h ⊥ ?_⟩
  intro x hx
  rw [Submodule.mem_bot] at hx
  rw [hx]
  exact cubic_zero h

theorem equations (hp : 3 < p) (h : P.IsHomogeneous 3) :
    ∃ U : Submodule K (ι → K), codim U ≤ strength P ∧ ∀ x ∈ U, eval x P = 0 := by
  obtain ⟨L,Q,hl,he⟩ := minimizing hp h
  choose f hf using fun i => eval_one (hl i).1
  let A := LinearMap.pi f
  refine ⟨A.ker,codim_equations A,?_⟩
  intro x hx
  rw [he,map_sum]
  refine sum_eq_zero fun i _ => ?_
  have hi : f i x = 0 := congrFun (LinearMap.mem_ker.mp hx) i
  rw [map_mul, ← hf, hi, zero_mul]

theorem generators_bound (hp : 3 < p) (h : P.IsHomogeneous 3)
    (G : Fin r → MvPolynomial ι K) (hd : ∀ i, (G i).totalDegree ≤ 2)
    (ha : P ∈ Algebra.adjoin K (Set.range G)) : strength P ≤ r := by
  choose f hf using fun i => odd_part (G i) (hd i)
  let A := LinearMap.pi f
  refine (strength_le hp h A.ker ?_).trans (codim_equations A)
  intro x hx
  have he : eval x P = eval (-x) P := by
    clear h
    induction ha using Algebra.adjoin_induction with
    | mem _ hy =>
      obtain ⟨i,rfl⟩ := hy
      exact sub_eq_zero.mp ((hf i x).symm.trans (congrFun (LinearMap.mem_ker.mp hx) i))
    | algebraMap a => simp
    | add _ _ _ _ ha hb => rw [map_add,map_add,ha,hb]
    | mul _ _ _ _ ha hb => rw [map_mul,map_mul,ha,hb]
  have ho : eval (-x) P = -eval x P := by
    refine cubic_induction (q := fun F => eval (-x) F = -eval x F) h ?_ ?_ ?_
    · simp
    · intro _ _ h₁ h₂; rw [map_add,map_add,h₁,h₂,neg_add]
    · intros; simp
  have h2 := CharP.cast_ne_zero_of_ne_of_prime K Nat.prime_two (show p ≠ 2 by omega)
  norm_num at h2
  exact (mul_eq_zero.mp ((two_mul _).trans (eq_neg_iff_add_eq_zero.mp (he.trans ho)))).resolve_left h2

end
end TruthMines.CubicStrength
