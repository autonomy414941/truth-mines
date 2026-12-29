module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.AbelianBaseChange.HeckeEulerProduct
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.PermutationOrders
public import TruthMines.Core.Analysis.Meromorphic.HermitianReflection

/-! # Exact orders and conjugate pairing of actual imprimitive twists -/

@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction

open NumberField WeierstrassCurve Polynomial Complex Filter Set Topology
open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Arith.Thesis
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.EllipticArithmetic.BSD
open TruthMines.Core.Analysis.Meromorphic
open scoped Classical ComplexConjugate

variable {K : Type*} [Field K] [NumberField K]

private theorem heckeEuler_inv_conj (χ : CFT.Hecke K) (v : FinPlace K) :
    ((χ⁻¹).euler v : ℂ)=conj (χ.euler v : ℂ) := by
  rw [CFT.Hecke.euler_inv]
  by_cases hu : χ.Unramified v
  · have hn : ‖(χ.euler v : ℂ)‖=1 := by simp [CFT.Hecke.euler,hu]
    have hz : (χ.euler v : ℂ)≠0 := by
      intro h
      rw [h,norm_zero] at hn
      exact zero_ne_one hn
    push_cast
    apply inv_eq_of_mul_eq_one_left
    rw [mul_comm,Complex.mul_conj',hn]
    norm_num
  · simp [CFT.Hecke.euler,hu]

private theorem conj_eval_integerPolynomial (P : ℤ[X]) (x : ℂ) :
    conj ((P.map (Int.castRingHom ℂ)).eval x) =
      (P.map (Int.castRingHom ℂ)).eval (conj x) := by
  have hh := (Polynomial.eval₂_hom (p:=P.map (Int.castRingHom ℂ))
    (starRingEnd ℂ) x).symm
  rw [Polynomial.eval₂_eq_eval_map,Polynomial.map_map] at hh
  have hc : (starRingEnd ℂ).comp (Int.castRingHom ℂ)=Int.castRingHom ℂ := by
    ext
    simp
  rw [hc] at hh
  exact hh

private theorem normVariable_conj (v : FinPlace K) (s : ℂ) :
    conj ((v.asIdeal.absNorm:ℂ)^(-conj s))=(v.asIdeal.absNorm:ℂ)^(-s) := by
  have he : (v.asIdeal.absNorm:ℂ).arg≠Real.pi := by simp [Real.pi_ne_zero.symm]
  simpa only [map_natCast,map_neg] using (Complex.conj_cpow (v.asIdeal.absNorm:ℂ) (-s) he).symm

theorem ellipticHeckeScaledEulerFactor_inv_reflect (W : WeierstrassCurve K)
    (S : Finset (FinPlace K)) (χ : CFT.Hecke K) (s : ℂ) (v : FinPlace K) :
    ellipticHeckeScaledEulerFactor W S χ⁻¹ s v =
      conj (ellipticHeckeScaledEulerFactor W S χ (conj s) v) := by
  by_cases hv : v∈S
  · simp [ellipticHeckeScaledEulerFactor,hv]
  simp only [ellipticHeckeScaledEulerFactor,hv,if_false,scaledNumberFieldEulerFactor,
    map_inv₀,conj_eval_integerPolynomial,map_mul,normVariable_conj,← heckeEuler_inv_conj]

theorem ellipticHeckeScaledEulerProduct_inv_reflect (W : WeierstrassCurve K)
    (S : Finset (FinPlace K)) (χ : CFT.Hecke K) {z : ℂ} (hz : (3:ℝ)/2<z.re) :
    ellipticHeckeScaledEulerProduct W S χ⁻¹ z =
      hermitianReflect (ellipticHeckeScaledEulerProduct W S χ) z := by
  have hc : (3:ℝ)/2<(conj z).re := by simpa using hz
  have h := (hasProd_ellipticHeckeScaledEulerProduct W S χ hc).map
    (starRingEnd ℂ) Complex.continuous_conj
  have hi := hasProd_ellipticHeckeScaledEulerProduct W S χ⁻¹ hz
  exact hi.unique (h.congr_fun fun v => (ellipticHeckeScaledEulerFactor_inv_reflect W S χ z v))

/-- A meromorphic continuation of the indicated scaled Euler product.
For omissions covering a good integral model's exceptional primes,
this is a genuine imprimitive Hecke-twist continuation. No central
holomorphy assertion is implicit. -/
def HasMeromorphicEllipticHeckeScaledEulerProduct (W : WeierstrassCurve K)
    (S : Finset (FinPlace K)) (χ : CFT.Hecke K) (M : ℂ→ℂ) : Prop :=
  Meromorphic M ∧ ∀ z : ℂ, (3:ℝ)/2 < z.re→M z=ellipticHeckeScaledEulerProduct W S χ z

theorem ellipticHeckeScaledContinuation_ne_top
    {W : WeierstrassCurve K} {S : Finset (FinPlace K)} {χ : CFT.Hecke K}
    {M : ℂ→ℂ} (hM : HasMeromorphicEllipticHeckeScaledEulerProduct W S χ M) (z : ℂ) :
    meromorphicOrderAt M z≠⊤ := by
  have h2 : meromorphicOrderAt M (2:ℂ)≠⊤ := by
    intro he
    have hzero := meromorphicOrderAt_eq_top_iff.mp he
    have hopen : IsOpen {w : ℂ | (3:ℝ)/2<w.re} := isOpen_lt continuous_const Complex.continuous_re
    have hn : ∀ᶠ w in 𝓝[≠] (2:ℂ),M w≠0 := by
      apply eventually_nhdsWithin_of_eventually_nhds
      filter_upwards [hopen.mem_nhds (show (3:ℝ)/2<(2:ℂ).re by norm_num)] with w hw
      rw [hM.2 w hw]
      exact ellipticHeckeScaledEulerProduct_ne_zero W S χ hw
    obtain ⟨w,hw0,hwn⟩ := (hzero.and hn).exists
    exact hwn hw0
  exact hM.1.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
    isPreconnected_univ (mem_univ 2) (mem_univ z) h2

def ellipticHeckeScaledCentralOrder
    {W : WeierstrassCurve K} {S : Finset (FinPlace K)} {χ : CFT.Hecke K}
    {M : ℂ→ℂ} (hM : HasMeromorphicEllipticHeckeScaledEulerProduct W S χ M) : ℤ :=
  (meromorphicOrderAt M 1).untop (ellipticHeckeScaledContinuation_ne_top hM 1)

theorem coe_ellipticHeckeScaledCentralOrder
    {W : WeierstrassCurve K} {S : Finset (FinPlace K)} {χ : CFT.Hecke K}
    {M : ℂ→ℂ} (hM : HasMeromorphicEllipticHeckeScaledEulerProduct W S χ M) :
    (ellipticHeckeScaledCentralOrder hM : WithTop ℤ)=meromorphicOrderAt M 1 :=
  WithTop.coe_untop _ _

/-- Two conjugate continuations of the scaled Euler products have the
same central order even before holomorphy is known. In the good-model
omission regime these are the actual imprimitive twists. -/
theorem ellipticHeckeScaledCentralOrder_inv
    {W : WeierstrassCurve K} {S : Finset (FinPlace K)} {χ : CFT.Hecke K}
    {M N : ℂ→ℂ}
    (hM : HasMeromorphicEllipticHeckeScaledEulerProduct W S χ M)
    (hN : HasMeromorphicEllipticHeckeScaledEulerProduct W S χ⁻¹ N) :
    ellipticHeckeScaledCentralOrder hN=ellipticHeckeScaledCentralOrder hM := by
  have hMr : MeromorphicOn (hermitianReflect M) univ :=
    hermitianReflect_meromorphicOn hM.1.meromorphicOn
  have hopen : IsOpen {w : ℂ | (3:ℝ)/2<w.re} := isOpen_lt continuous_const Complex.continuous_re
  have he2 : N =ᶠ[𝓝[≠] (2:ℂ)] hermitianReflect M := by
    apply eventually_nhdsWithin_of_eventually_nhds
    filter_upwards [hopen.mem_nhds (show (3:ℝ)/2<(2:ℂ).re by norm_num)] with w hw
    rw [hN.2 w hw,ellipticHeckeScaledEulerProduct_inv_reflect W S χ hw]
    unfold hermitianReflect
    rw [hM.2 (conj w) (by simpa using hw)]
  have he1 := mero_eq hN.1.meromorphicOn hMr he2 1
  have ho := (meromorphicOrderAt_congr he1).trans
    (show meromorphicOrderAt (hermitianReflect M) 1=meromorphicOrderAt M 1 from
      by simpa using hermitianReflect_meromorphicOrderAt_real (1:ℝ) (hM.1 1))
  apply WithTop.coe_inj.mp
  rw [coe_ellipticHeckeScaledCentralOrder,coe_ellipticHeckeScaledCentralOrder,ho]

/-- Removing any finite Euler factors changes neither the central
meromorphic order nor, when present, central holomorphy. The
continuation is constructed, not presumed. -/
theorem ellipticHeckeScaledContinuation_change_omissions
    {W : WeierstrassCurve K} {S : Finset (FinPlace K)} (T : Finset (FinPlace K))
    {χ : CFT.Hecke K} {M : ℂ→ℂ}
    (hM : HasMeromorphicEllipticHeckeScaledEulerProduct W S χ M) :
    ∃ N : ℂ→ℂ, HasMeromorphicEllipticHeckeScaledEulerProduct W T χ N ∧
      meromorphicOrderAt N 1=meromorphicOrderAt M 1 ∧
      (AnalyticAt ℂ M 1 → AnalyticAt ℂ N 1) := by
  let Q := ellipticHeckeScaledOmissionCorrection W S T χ
  obtain ⟨hQm,hQa,hQ⟩ := ellipticHeckeScaledEulerOmissions W S T χ
  refine ⟨Q*M,⟨hQm.mul hM.1,?_⟩,?_ ,?_⟩
  · intro z hz
    change Q z*M z = ellipticHeckeScaledEulerProduct W T χ z
    rw [hM.2 z hz,← hQ z hz]
  · exact meromorphicOrderAt_mul_of_ne_zero (hQa 1 (by norm_num)).1 (hQa 1 (by norm_num)).2
  · intro h
    exact (hQa 1 (by norm_num)).1.mul h

/-- Every integer weight invariant under a fixed-point-free involution
has even total on an invariant finite set. -/
private theorem even_sum_of_involution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (i : ι ≃ ι) (hinv : ∀ x, i (i x)=x)
    (hs : ∀ x∈s,i x∈s) (hfix : ∀ x∈s,i x≠x)
    (f : ι→ℤ) (hf : ∀ x∈s,f (i x)=f x) :
    Even (∑ x∈s,f x) := by
  let e := Fintype.equivFin ι
  let r := s.filter (fun x=>e x<e (i x))
  let t := s.filter (fun x=>e (i x)<e x)
  have hu : r∪t=s := by
    ext x
    simp only [r,t,Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro (⟨hx,_⟩|⟨hx,_⟩) <;> exact hx
    · intro hx
      have hne : e x≠e (i x) := fun he => hfix x hx (e.injective he).symm
      rcases lt_or_gt_of_ne hne with hl|hr
      · exact Or.inl ⟨hx,hl⟩
      · exact Or.inr ⟨hx,hr⟩
  have hdisj : Disjoint r t := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (not_lt_of_ge (Finset.mem_filter.mp hx).2.le) (Finset.mem_filter.mp hy).2
  have hmap : r.map i.toEmbedding=t := by
    ext x
    rw [Finset.mem_map]
    constructor
    · rintro ⟨y,hy,rfl⟩
      have hy' := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨hs y hy'.1,by simpa [hinv] using hy'.2⟩
    · intro hx
      have hx' := Finset.mem_filter.mp hx
      refine ⟨i x,Finset.mem_filter.mpr ⟨hs x hx'.1,?_⟩,hinv x⟩
      simpa [hinv] using hx'.2
  have heq : (∑ x∈t,f x)=∑ x∈r,f x := by
    rw [← hmap,Finset.sum_map]
    exact Finset.sum_congr rfl fun x hx=>hf x (Finset.mem_filter.mp hx).1
  refine ⟨∑ x∈r,f x,?_⟩
  rw [← hu,Finset.sum_union hdisj,heq]

private theorem inv_ne_self_of_odd_card {G : Type*} [Group G] [Fintype G]
    (hodd : Odd (Fintype.card G)) {x : G} (hx : x≠1) : x⁻¹≠x := by
  intro he
  have hp : x^2=1 := by
    calc x^2=x*x := pow_two x
      _=x*x⁻¹ := congrArg (fun y=>x*y) he.symm
      _=1 := mul_inv_cancel x
  obtain ⟨m,hm⟩ := hodd
  have hc : x ^ Fintype.card G = 1 := pow_card_eq_one
  have hcard : Fintype.card G=2*m+1 := by omega
  rw [hcard,pow_add,pow_mul,hp,one_pow,one_mul,pow_one] at hc
  exact hx hc

/-- For the actual rank-one norm-kernel of an odd-degree abelian field
extension, inversion pairs every nontrivial character. -/
private theorem even_nontrivial_kernel_order_sum
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (e : F≤L) [letI := incAlg e; IsGalois F L]
    [letI := incAlg e; IsMulCommutative Gal(L/F)]
    (hodd : letI := incAlg e; Odd (Module.finrank F L))
    (f : heckeBaseChangeKer e→ℤ) (hf : ∀ χ≠1,f χ⁻¹=f χ) :
    Even (∑ χ ∈ (Finset.univ : Finset (heckeBaseChangeKer e)).erase 1,f χ) := by
  letI := incAlg e
  let G := heckeBaseChangeKer e
  have hc : Odd (Fintype.card G) := by
    rw [card_fintype_heckeBaseChangeKer_of_abelian e]
    exact hodd
  let i : G ≃ G :=
    { toFun := fun x => x⁻¹
      invFun := fun x => x⁻¹
      left_inv := fun x => inv_inv x
      right_inv := fun x => inv_inv x }
  let s := (Finset.univ : Finset G).erase 1
  refine even_sum_of_involution s i (fun x=>inv_inv x) ?_ ?_ f ?_
  · intro χ hχ
    have hne : χ≠1 := (Finset.mem_erase.mp hχ).1
    exact Finset.mem_erase.mpr ⟨fun h => hne (inv_eq_one.mp h),Finset.mem_univ _⟩
  · intro χ hχ
    exact inv_ne_self_of_odd_card hc (Finset.mem_erase.mp hχ).1
  · intro χ hχ
    exact hf χ (Finset.mem_erase.mp hχ).1


/-- Construct the actual extension continuation from continuations
of the base and every nontrivial indicated scaled twist. The product
is multiplied by an actual analytic unit on the central half-plane. -/
theorem ellipticAbelianContinuation
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (e : F≤L) [letI := incAlg e; IsGalois F L]
    [letI := incAlg e; IsMulCommutative Gal(L/F)]
    (W : WeierstrassCurve F) [W.IsElliptic] (S : Finset (FinPlace F))
    (Mbase : ℂ→ℂ) (M : heckeBaseChangeKer e→ℂ→ℂ)
    (hbase : HasMeromorphicHasseWeilContinuation W Mbase)
    (hm : ∀ χ≠1,HasMeromorphicEllipticHeckeScaledEulerProduct W S χ.1 (M χ)) :
    ∃ Q : ℂ→ℂ, Meromorphic Q ∧
      (∀ z, (1:ℝ)/2<z.re → AnalyticAt ℂ Q z ∧ Q z≠0) ∧
      HasMeromorphicFieldLSeries e W
        (Q*(Mbase*(fun z=>∏ χ∈(Finset.univ : Finset (heckeBaseChangeKer e)).erase 1,M χ z))) := by
  let s := (Finset.univ : Finset (heckeBaseChangeKer e)).erase 1
  obtain ⟨I,C,hΔ,Q,hWI,hQdef,hQm,hQa,hProjection⟩ :=
    ellipticAbelianEulerProjection_scaled e W S
  let B : ℂ→ℂ := fun z=>∏ χ∈s,M χ z
  have hBeq : B = ∏ χ ∈ s, M χ := by
    funext z
    simp [B,Finset.prod_apply]
  have hBm : Meromorphic B := by
    rw [hBeq]
    exact fun z => MeromorphicAt.prod fun χ hχ => (hm χ (Finset.mem_erase.mp hχ).1).1 z
  refine ⟨Q,hQm,hQa,⟨hQm.mul (hbase.1.mul hBm),?_⟩⟩
  intro z hz
  change Q z*(Mbase z*∏ χ∈s,M χ z)=fieldLSeries e W z
  rw [hbase.2 z hz]
  have hprod : (∏ χ∈s,M χ z)=∏ χ∈s,ellipticHeckeScaledEulerProduct W S χ.1 z :=
    Finset.prod_congr rfl fun χ hχ=>(hm χ (Finset.mem_erase.mp hχ).1).2 z hz
  rw [hprod,← mul_assoc]
  exact (hProjection z hz).symm

/-- Central holomorphy is preserved under this actual construction
when the base and all nontrivial input continuations are holomorphic
at the central point. This is a consequence, not an automorphy theorem. -/
theorem ellipticAbelianContinuation_analyticAt
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (e : F≤L) [letI := incAlg e; IsGalois F L]
    [letI := incAlg e; IsMulCommutative Gal(L/F)]
    (W : WeierstrassCurve F) [W.IsElliptic] (S : Finset (FinPlace F))
    (Mbase : ℂ→ℂ) (M : heckeBaseChangeKer e→ℂ→ℂ)
    (hbase : HasMeromorphicHasseWeilContinuation W Mbase)
    (hm : ∀ χ≠1,HasMeromorphicEllipticHeckeScaledEulerProduct W S χ.1 (M χ))
    (hba : AnalyticAt ℂ Mbase 1) (hma : ∀ χ≠1,AnalyticAt ℂ (M χ) 1) :
    ∃ T, HasMeromorphicFieldLSeries e W T ∧ AnalyticAt ℂ T 1 := by
  obtain ⟨Q,hQm,hQa,hT⟩ := ellipticAbelianContinuation e W S Mbase M hbase hm
  refine ⟨_,hT,(hQa 1 (by norm_num)).1.mul (hba.mul ?_)⟩
  let J := (Finset.univ : Finset (heckeBaseChangeKer e)).erase 1
  have hprod (t : Finset (heckeBaseChangeKer e)) (ht : t⊆J) :
      AnalyticAt ℂ (fun z=>∏ χ∈t,M χ z) 1 := by
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact analyticAt_const
    | insert χ t hχ ih =>
      have hχJ : χ∈J := ht (Finset.mem_insert_self χ t)
      have htJ : t⊆J := fun _ hx=>ht (Finset.mem_insert_of_mem hx)
      simp only [Finset.prod_insert hχ]
      exact (hma χ (Finset.mem_erase.mp hχJ).1).mul (ih htJ)
  exact hprod J (Finset.Subset.rfl)

/-- For any finite abelian extension, the actual Hasse-Weil central-order
difference is the sum of the indicated nontrivial scaled twist
orders. For any good-model omission set these are the actual
imprimitive characteristic twists. Changing finite omissions does not
change their central orders. Negative orders are allowed. -/
theorem ellipticAbelianCentralOrder_sum
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (e : F≤L) [letI := incAlg e; IsGalois F L]
    [letI := incAlg e; IsMulCommutative Gal(L/F)]
    (W : WeierstrassCurve F) [W.IsElliptic] (S : Finset (FinPlace F))
    (Mtop Mbase : ℂ→ℂ) (M : heckeBaseChangeKer e→ℂ→ℂ)
    (htop : HasMeromorphicFieldLSeries e W Mtop)
    (hbase : HasMeromorphicHasseWeilContinuation W Mbase)
    (hm : ∀ χ≠1,HasMeromorphicEllipticHeckeScaledEulerProduct W
      S χ.1 (M χ)) :
    fieldCentralOrder htop =
      (meromorphicOrderAt Mbase 1).untop
        (meromorphicOrderAt_ne_top_of_hasseWeil_agreement hbase.1 hbase.2 1) +
      ∑ χ∈(Finset.univ : Finset (heckeBaseChangeKer e)).erase 1,
        (if h : χ≠1 then ellipticHeckeScaledCentralOrder (hm χ h) else 0) := by
  let G := heckeBaseChangeKer e
  let s := (Finset.univ : Finset G).erase 1
  let weight : G→ℤ := fun χ => if h : χ≠1 then ellipticHeckeScaledCentralOrder (hm χ h) else 0
  let d := ∑ χ∈s,weight χ
  have hwt (χ : G) (hχ : χ∈s) :
      (weight χ : WithTop ℤ)=meromorphicOrderAt (M χ) 1 := by
    have hn : χ≠1 := (Finset.mem_erase.mp hχ).1
    rw [show weight χ=ellipticHeckeScaledCentralOrder (hm χ hn) from dif_pos hn,
      coe_ellipticHeckeScaledCentralOrder]
  let B : ℂ→ℂ := Mbase*(fun z=>∏ χ∈s,M χ z)
  obtain ⟨Q,hQm,hQa,hT⟩ := ellipticAbelianContinuation e W S Mbase M hbase hm
  have hopen : IsOpen {w : ℂ | (3:ℝ)/2<w.re} := isOpen_lt continuous_const Complex.continuous_re
  have he2 : Mtop =ᶠ[𝓝[≠] (2:ℂ)] Q*B := by
    apply eventually_nhdsWithin_of_eventually_nhds
    filter_upwards [hopen.mem_nhds (show (3:ℝ)/2<(2:ℂ).re by norm_num)] with z hz
    exact (htop.2 z hz).trans (hT.2 z hz).symm
  have he1 := mero_eq htop.1.meromorphicOn hT.1.meromorphicOn he2 1
  have ho := meromorphicOrderAt_congr he1
  rw [meromorphicOrderAt_mul_of_ne_zero (hQa 1 (by norm_num)).1 (hQa 1 (by norm_num)).2] at ho
  change meromorphicOrderAt Mtop 1 =
    meromorphicOrderAt (Mbase*(fun z => ∏ χ∈s,M χ z)) 1 at ho
  have hPeq : (fun z=>∏ χ ∈ s,M χ z) = ∏ χ ∈ s,M χ := by
    funext z
    simp [Finset.prod_apply]
  rw [hPeq,meromorphicOrderAt_mul (hbase.1 1) (MeromorphicAt.prod
    fun χ hχ => (hm χ (Finset.mem_erase.mp hχ).1).1 1),
    meromorphicOrderAt_prod (fun χ hχ => (hm χ (Finset.mem_erase.mp hχ).1).1 1)] at ho
  have hd : (d : WithTop ℤ)=∑ χ∈s,meromorphicOrderAt (M χ) 1 := by
    change WithTop.addHom (∑ χ∈s,weight χ)=_
    rw [map_sum]
    exact Finset.sum_congr rfl hwt
  change fieldCentralOrder htop = _ + d
  apply WithTop.coe_eq_coe.mp
  rw [coe_fieldCentralOrder htop,WithTop.coe_add,WithTop.coe_untop,hd,ho]


/-- Odd-degree abelian base change preserves parity of the actual
central order when the indicated scaled twist continuations exist.
Poles are allowed in all input continuations. -/
theorem ellipticAbelianCentralOrder_odd
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (e : F≤L) [letI := incAlg e; IsGalois F L]
    [letI := incAlg e; IsMulCommutative Gal(L/F)]
    (hodd : letI := incAlg e; Odd (Module.finrank F L))
    (W : WeierstrassCurve F) [W.IsElliptic] (S : Finset (FinPlace F))
    (Mtop Mbase : ℂ→ℂ) (M : heckeBaseChangeKer e→ℂ→ℂ)
    (htop : HasMeromorphicFieldLSeries e W Mtop)
    (hbase : HasMeromorphicHasseWeilContinuation W Mbase)
    (hm : ∀ χ≠1,HasMeromorphicEllipticHeckeScaledEulerProduct W S χ.1 (M χ)) :
    Even (fieldCentralOrder htop -
      (meromorphicOrderAt Mbase 1).untop
        (meromorphicOrderAt_ne_top_of_hasseWeil_agreement hbase.1 hbase.2 1)) := by
  rw [ellipticAbelianCentralOrder_sum e W S Mtop Mbase M htop hbase hm,add_sub_cancel_left]
  apply even_nontrivial_kernel_order_sum e hodd
  intro χ hχ
  have hi : χ⁻¹≠1 := fun he=>hχ (inv_eq_one.mp he)
  simp only [dif_pos hi,dif_pos hχ]
  exact ellipticHeckeScaledCentralOrder_inv (hm χ hχ) (hm χ⁻¹ hi)

/-- In any finite abelian extension, central holomorphy of every
nontrivial indicated scaled twist gives monotonicity of the actual
central order. No odd-degree assumption is needed. -/
theorem ellipticAbelianCentralOrder_mono
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (e : F≤L) [letI := incAlg e; IsGalois F L]
    [letI := incAlg e; IsMulCommutative Gal(L/F)]
    (W : WeierstrassCurve F) [W.IsElliptic] (S : Finset (FinPlace F))
    (Mtop Mbase : ℂ→ℂ) (M : heckeBaseChangeKer e→ℂ→ℂ)
    (htop : HasMeromorphicFieldLSeries e W Mtop)
    (hbase : HasMeromorphicHasseWeilContinuation W Mbase)
    (hm : ∀ χ≠1,HasMeromorphicEllipticHeckeScaledEulerProduct W S χ.1 (M χ))
    (han : ∀ χ≠1,AnalyticAt ℂ (M χ) 1) :
    (meromorphicOrderAt Mbase 1).untop
        (meromorphicOrderAt_ne_top_of_hasseWeil_agreement hbase.1 hbase.2 1) ≤
      fieldCentralOrder htop := by
  rw [ellipticAbelianCentralOrder_sum e W S Mtop Mbase M htop hbase hm]
  apply le_add_of_nonneg_right
  apply Finset.sum_nonneg
  intro χ hχ
  have hn : χ≠1 := (Finset.mem_erase.mp hχ).1
  rw [dif_pos hn]
  apply WithTop.coe_le_coe.mp
  rw [coe_ellipticHeckeScaledCentralOrder (hm χ hn)]
  exact (han χ hn).meromorphicOrderAt_nonneg

end TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction
