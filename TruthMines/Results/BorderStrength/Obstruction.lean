module

public import TruthMines.Results.BorderStrength.Saturation

/-! Two orthogonal subspaces whose dimensions sum to more than 2m cannot fit in
the 2m-dimensional space of a putative decomposition. -/

@[expose] public section

open Finset Module TruthMines.Core.Algebra.PolynomialStrength

namespace TruthMines.Results.BorderStrength

noncomputable section

variable {I J A B K V : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Field K]
  [AddCommGroup V] [Module K V]

theorem cross_four (w : I → J → K) (a x : I → K) (u y : J → K) :
    cross (fun x y => four w x x y y) a x u y = 4 * four w a x u y := by
  simp only [cross,four,Pi.add_apply,sum_mul,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem obstruction [CharZero K] {w : I → J → K} (hw : Separates w)
    (F : Map₂ K V B) (hs : ∀ x y, F x y = F y x)
    (l : (I → K) →ₗ[K] V) (r : (J → K) →ₗ[K] V)
    (L : (I → K) →ₗ[K] (A → K)) (R : (J → K) →ₗ[K] (A → K))
    (h : ∀ x, L x = 0 → ∀ y, R y = 0 → norm F (l x + r y) = 2 * four w x x y y)
    (hw' : ∀ j, ∑ i, w i j ≠ 0) (hn : 4 ≤ Fintype.card I)
    (hd : Fintype.card I + 4 * (Fintype.card I - 1) ≤ Fintype.card J + 3)
    (hc : Fintype.card A + Fintype.card B < Fintype.card I) : False := by
  obtain ⟨a,ha,ha',ha₁⟩ : ∃ a : I → K, L a = 0 ∧
      (∀ x : I → K, L x = 0 → (∀ i, a i * x i = 0) → x = 0) ∧ (Fintype.card A = 0 → a = 1) := by
    by_cases hA : Fintype.card A = 0
    · have : IsEmpty A := Fintype.card_eq_zero_iff.mp hA
      exact ⟨1,Subsingleton.elim _ _,fun x _ hx => funext fun i => by simpa using hx i,
        fun _ => rfl⟩
    obtain ⟨a,ha,ha'⟩ := faithful L
    exact ⟨a,ha,ha',fun h => (hA h).elim⟩
  have hj : Fintype.card I ≤ Fintype.card J := by omega
  have hxy (x) (hx : L x = 0) (y) (hy : R y = 0) :
      mixed F (l x) (r y) = four w x x y y := by
    simpa using translate w F hs l r L R h _ hx _ (map_zero R) _ hy
  let G := (F (l a)).comp l
  let N := F.compl₁₂ r r
  let M := (F (l a)).comp r
  let S := R.prod M
  have he (x) (hx : L x = 0) (u) (hu : S u = 0) (y) (hy : S y = 0) :
      pair B K (G x) (N u y) = four w a x u y := by
    have hu' : F (l a) (r u) = 0 := congrArg Prod.snd hu
    have hy' : F (l a) (r y) = 0 := congrArg Prod.snd hy
    apply mul_left_cancel₀ (show (4 : K) ≠ 0 by norm_num)
    exact (cross_mixed F hs _ _ _ _ hu' hy').symm.trans
      ((cross_congr l r (mixed F) (fun x y => four w x x y y) L.ker R.ker
        hxy a x u y ha hx (congrArg Prod.fst hu) (congrArg Prod.fst hy)).trans
        (cross_four w a x u y))
  have hR : finrank K R.range ≤ Fintype.card A := by simpa using R.range.finrank_le
  have hjoint : finrank K S.range = finrank K R.range +
      finrank K (M.comp R.ker.subtype).range := joint R M
  obtain ⟨u,hu,hu'⟩ := large_image hw L a ha' S G N hj he
  have ho₁ : ∀ z ∈ LinearMap.range (M.comp R.ker.subtype),
      ∀ z' ∈ LinearMap.range ((N u).comp S.ker.subtype), pair B K z z' = 0 := by
    rintro _ ⟨⟨x,hx⟩,rfl⟩ _ ⟨⟨y,hy⟩,rfl⟩
    have hy' : S y = 0 := hy
    exact first_orthogonal w F hs l r L R h a ha x hx u (congrArg Prod.fst hu)
      y (congrArg Prod.fst hy') (congrArg Prod.snd hu) (congrArg Prod.snd hy')
  have hf₁ := orthogonal_bound _ _ ho₁
  let T := S.prod (N u)
  have ht : finrank K T.range = finrank K S.range +
      finrank K ((N u).comp S.ker.subtype).range := joint S (N u)
  have ho (v) (hv : T v = 0) (y) (hy : T y = 0) :
      ∀ z ∈ LinearMap.range ((N u).comp S.ker.subtype), pair B K z (N v y) = 0 := by
    rintro _ ⟨⟨x,hx⟩,rfl⟩
    have hx' : S x = 0 := hx
    have hy' : T y = 0 := hy
    have h₁ : F (r u) (r v) = 0 := congrArg Prod.snd hv
    have h₂ : F (r u) (r y) = 0 := congrArg Prod.snd hy'
    have h₃ : R v = 0 := congrArg Prod.fst (show S v = 0 from congrArg Prod.fst hv)
    have h₄ : R y = 0 := congrArg Prod.fst (show S y = 0 from congrArg Prod.fst hy')
    have hr (x) (hx : R x = 0) (y) (hy : R y = 0) :
        norm F (r x + r y) = 2 * four (fun _ _ : J => (0 : K)) x x y y := by
      have hh := h _ (map_zero L) (x+y) (by rw [map_add,hx,hy,zero_add])
      simpa [four] using hh
    exact first_orthogonal _ F hs r r R R hr u (congrArg Prod.fst hu)
      x (congrArg Prod.fst hx') v h₃ y h₄ h₁ h₂
  obtain ⟨v,hv,hv'⟩ := large_image hw L a ha' T G N hj
    (fun x hx y hy z hz => he x hx y (congrArg Prod.fst hy) z (congrArg Prod.fst hz))
  have hf : finrank K ((N u).comp S.ker.subtype).range +
      finrank K ((N v).comp T.ker.subtype).range ≤ 2 * Fintype.card B := by
    apply orthogonal_bound
    rintro z hz _ ⟨⟨y,hy⟩,rfl⟩
    exact ho v hv y hy z hz
  have hA : Fintype.card A = 0 := by omega
  have hsat : finrank K (M.comp R.ker.subtype).range +
      finrank K ((N u).comp S.ker.subtype).range = 2 * Fintype.card B := by omega
  refine no_flat w hw' T (by omega) ?_
  intro b hb y hy
  rw [← ha₁ hA,← he _ ha b (congrArg Prod.fst hb) y (congrArg Prod.fst hy)]
  obtain ⟨⟨z,hz⟩,hz'⟩ := saturated _ _ ho₁ hsat (ho b hb y hy)
  rw [← hz']
  change pair B K (F (l a) (l a)) (F (l a) (r z)) = 0
  refine odd_zero _ hs _ _ (fun c => ?_)
  have hz' : R z = 0 := hz
  have he' : L (c • a) = 0 := by rw [map_smul,ha,smul_zero]
  rw [← map_smul,sub_eq_add_neg,← map_neg,h _ he' _ hz',h _ he' _ (by rw [map_neg,hz',neg_zero])]
  simp [four]

end
end TruthMines.Results.BorderStrength
