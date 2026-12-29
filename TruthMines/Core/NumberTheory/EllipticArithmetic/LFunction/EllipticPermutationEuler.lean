module

public import TruthMines.Core.NumberTheory.Arith.Artin.ArtinResidueRelation
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.GoodFactorByDegree

/-! # Good-place elliptic Euler products for genuine permutation relations -/

@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction

open NumberField Polynomial Multiset
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.Arith
open scoped Classical

private theorem bag_eq_of_same_first {α β : Type*} (a b : Multiset (α × β))
    (h : a.map Prod.fst = b.map Prod.fst)
    (heq : ∀ x ∈ a, ∀ y ∈ b, x.1=y.1 → x.2=y.2) : a=b := by
  classical
  induction a using Multiset.induction_on generalizing b with
  | empty =>
    simpa [eq_comm] using h
  | cons x a ih =>
    have hx : x.1 ∈ b.map Prod.fst := by rw [← h,Multiset.map_cons]; exact Multiset.mem_cons_self _ _
    obtain ⟨y,hy,hy'⟩ := Multiset.mem_map.mp hx
    have hxy : x=y := Prod.ext hy'.symm (heq x (Multiset.mem_cons_self _ _) y hy hy'.symm)
    subst y
    have h' : a.map Prod.fst = (b.erase x).map Prod.fst := by
      rw [← Multiset.cons_erase hy,Multiset.map_cons,Multiset.map_cons,Multiset.cons_inj_right] at h
      exact h
    have he : a=b.erase x := ih _ h' fun z hz t ht hzt =>
      heq z (Multiset.mem_cons_of_mem hz) t (Multiset.mem_of_mem_erase ht) hzt
    rw [he,Multiset.cons_erase hy]

private theorem map_finset_sum {ι α β : Type*} (f : α → β) (s : Finset ι)
    (a : ι → Multiset α) :
    (∑ i ∈ s, a i).map f = ∑ i ∈ s, (a i).map f :=
  map_sum (Multiset.mapAddMonoidHom f) _ _

variable {K : IntermediateField ℚ ℂ} [NumberField K]

private theorem finiteInc {F : IntermediateField ℚ ℂ} [NumberField F] (h : K ≤ F) :
    letI := incAlg h
    FiniteDimensional K F := by
  letI := incAlg h
  letI : IsScalarTower ℚ K F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Module.Finite.of_restrictScalars_finite ℚ K F

private def overEuler {F : IntermediateField ℚ ℂ} [NumberField F] (h : K ≤ F)
    (W : WeierstrassCurve K) (w : FinPlace F) (z : ℂ) : ℂ :=
  letI := incAlg h
  numberFieldEulerFactor (W.baseChange F) z w

private def placeFactorBag {F : IntermediateField ℚ ℂ} [NumberField F] (h : K ≤ F)
    (W : WeierstrassCurve K) (v : FinPlace K) (z : ℂ) : Multiset (ℕ × ℂ) :=
  (Artin.above h v).val.map (fun w => (w.relF (inc h),overEuler h W w z))

private theorem factorBag_first {F : IntermediateField ℚ ℂ} [NumberField F] (h : K ≤ F)
    (W : WeierstrassCurve K) (v : FinPlace K) (z : ℂ) :
    (placeFactorBag h W v z).map Prod.fst = residueDegrees h v := by
  simp [placeFactorBag,residueDegrees,Multiset.map_map]

private theorem factorBag_second_prod {F : IntermediateField ℚ ℂ} [NumberField F] (h : K ≤ F)
    (W : WeierstrassCurve K) (v : FinPlace K) (z : ℂ) :
    ((placeFactorBag h W v z).map Prod.snd).prod =
      ∏ w ∈ Artin.above h v, overEuler h W w z := by
  unfold placeFactorBag
  rw [Multiset.map_map]
  rfl

/-- Local Artin-formalism comparison for actual elliptic good factors.
The premise is a genuine character identity between induced trivial
representations of actual number fields, not a numerical spectral
condition. The proof compares actual residue fields of the same degree. -/
theorem elliptic_localEuler_of_permutation_character
    {ι κ : Type} (s : Finset ι) (t : Finset κ)
    (F : ι → IntermediateField ℚ ℂ) (G : κ → IntermediateField ℚ ℂ)
    [∀ i, NumberField (F i)] [∀ j, NumberField (G j)]
    (hF : ∀ i,K≤F i) (hG : ∀ j,K≤G j)
    (h : (∑ i ∈ s, ((Artin.triv qbar (GK (F i))).ind (hF i)).character) =
      ∑ j ∈ t, ((Artin.triv qbar (GK (G j))).ind (hG j)).character)
    (I : WeierstrassCurve (𝓞 K)) (v : FinPlace K) (hΔ : I.Δ ∉ v.asIdeal)
    (z : ℂ) :
    (∏ i ∈ s, ∏ w ∈ Artin.above (hF i) v,
      (letI := incAlg (hF i); numberFieldEulerFactor ((I.baseChange K).baseChange (F i)) z w)) =
      ∏ j ∈ t, ∏ u ∈ Artin.above (hG j) v,
      (letI := incAlg (hG j); numberFieldEulerFactor ((I.baseChange K).baseChange (G j)) z u) := by
  let W := I.baseChange K
  let a := ∑ i ∈ s,placeFactorBag (hF i) W v z
  let b := ∑ j ∈ t,placeFactorBag (hG j) W v z
  have hfirst : a.map Prod.fst = b.map Prod.fst := by
    dsimp [a,b]
    rw [map_finset_sum,map_finset_sum]
    simp only [factorBag_first]
    exact residueDegrees_sum_eq_of_character_eq s t F G hF hG h v
  have hmatch : ∀ x ∈ a, ∀ y ∈ b, x.1=y.1 → x.2=y.2 := by
    intro x hx y hy hxy
    obtain ⟨i,hi,hx⟩ : ∃ i ∈ s,x ∈ placeFactorBag (hF i) W v z := by
      simpa [a,Multiset.mem_sum] using hx
    obtain ⟨j,hj,hy⟩ : ∃ j ∈ t,y ∈ placeFactorBag (hG j) W v z := by
      simpa [b,Multiset.mem_sum] using hy
    obtain ⟨w,hw,rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨u,hu,rfl⟩ := Multiset.mem_map.mp hy
    letI := incAlg (hF i)
    letI := incAlg (hG j)
    letI := finiteInc (hF i)
    letI := finiteInc (hG j)
    let w' : FinPlace.Above (algebraMap K (F i)) v := ⟨w,(Artin.mem_above (hF i) v).mp hw⟩
    let u' : FinPlace.Above (algebraMap K (G j)) v := ⟨u,(Artin.mem_above (hG j) v).mp hu⟩
    exact goodIntegralLocalFactor_eq_of_inertiaDeg I v w' u' hΔ hxy z
  have hb := congrArg (fun m : Multiset (ℕ × ℂ) => (m.map Prod.snd).prod)
    (bag_eq_of_same_first a b hfirst hmatch)
  dsimp [a,b] at hb
  rw [map_finset_sum,map_finset_sum,Multiset.prod_sum,Multiset.prod_sum] at hb
  simpa only [factorBag_second_prod,overEuler,W] using hb

end TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction
