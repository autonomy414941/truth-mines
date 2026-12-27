module
public import TruthMines.Core.NumberTheory.Arith.Artin.ActualGaloisPermutation
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.PermutationOrders
public import TruthMines.Core.NumberTheory.EllipticArithmetic.BSD.QuadraticAnalyticDescent
public import Mathlib.Data.Fintype.BigOperators

/-! # Actual central holomorphy from positive permutation relations

This formulation chooses the proper intermediate fields from genuine
subgroups of the extension's Galois group. The trivial-character
relation constructs the missing base continuation, while the regular
relation bounds its actual meromorphic order. No free character
orders or assumed elliptic Euler factorizations occur.
-/

@[expose] public noncomputable section
set_option autoImplicit false
namespace TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction

open NumberField WeierstrassCurve
open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.EllipticArithmetic.BSD
open Filter Set Topology
open scoped Classical BigOperators

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
  (h : K≤L) [(GKrel K L).Normal]
  {G : Type*} [Group G]
  (e : letI := incAlg h; (L ≃ₐ[K] L) ≃* G)

private theorem fieldLSeries_ne_zero_aux {F : IntermediateField ℚ ℂ} [NumberField F]
    (hF : K≤F) (W : WeierstrassCurve K) {z : ℂ} (hz : (3:ℝ)/2<z.re) :
    fieldLSeries hF W z ≠ 0 := by
  letI := incAlg hF
  exact weierstrassLSeries_ne_zero (W.baseChange F) hz

/-- The actual permutation character of a subgroup of the finite Galois group. -/
def subgroupFixedCount (H : Subgroup G) (g : G) : ℕ :=
  Nat.card {x : G ⧸ H // g • x=x}

theorem actualRegularCharacter (g : GK K) :
    ((Artin.triv qbar (GK L)).ind h).character g =
      (subgroupFixedCount (⊥ : Subgroup G) (e (restrictRel h g)) : qbar) := by
  let f := actualQuotient h e
  have hf : Function.Surjective f := e.surjective.comp (restrictRel_surjective h)
  have heq : (⊥ : Subgroup G).comap f = GKrel K L := by
    ext x
    change f x = 1 ↔ x ∈ GKrel K L
    rw [← ker_restrictRel h]
    change e (restrictRel h x)=1 ↔ restrictRel h x=1
    rw [← e.map_one,e.injective.eq_iff]
  rw [Artin.character_triv_ind,Artin.character_perm,← heq,cosetFixedCount_comap f ⊥ hf]
  rfl

/-- An actual proper intermediate field with its native subgroup identity and an assumed holomorphic central continuation. -/
structure ProperFieldData (W : WeierstrassCurve K) (S : Subgroup G) where
  field : IntermediateField ℚ ℂ
  numberField : NumberField field
  inclusion : K≤field
  strictBase : K<field
  strictTop : field<L
  fixedSubgroup : GKrel K field = S.comap (actualQuotient h e)
  continuation : ℂ→ℂ
  meromorphic : letI := numberField; HasMeromorphicFieldLSeries inclusion W continuation
  analytic : AnalyticAt ℂ continuation 1
  character : letI := numberField; ∀ g : GK K,
    ((Artin.triv qbar (GK field)).ind inclusion).character g =
      (subgroupFixedCount S (e (restrictRel h g)) : qbar)

def chooseProperField
    (W : WeierstrassCurve K)
    (hproper : ∀ (F : IntermediateField ℚ ℂ) [NumberField F] (hF : K≤F),
      K<F → F<L → ∃ M, HasMeromorphicFieldLSeries hF W M ∧ AnalyticAt ℂ M 1)
    (S : Subgroup G) (hS : S≠⊥ ∧ S≠⊤) :
    ProperFieldData h e W S := by
  obtain ⟨F,nF,hF,hKF,hFL,hU,hchar⟩ :=
    exists_strictIntermediate_exact h e S hS.1 hS.2
  letI := nF
  choose M hm ha using hproper F hF hKF hFL
  exact ⟨F,nF,hF,hKF,hFL,hU,M,hm,ha,hchar⟩

/-- A positive trivial-character relation constructs a genuine
meromorphic continuation over the base from continuations of the
proper intermediate fields. -/
theorem baseContinuation_of_subgroup_relation
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : ι→Subgroup G) (Q : κ→Subgroup G)
    (hP : ∀ i,P i≠⊥ ∧ P i≠⊤) (hQ : ∀ j,Q j≠⊥ ∧ Q j≠⊤)
    (hrel : ∀ g : G, (∑ i,subgroupFixedCount (P i) g) =
      1 + ∑ j,subgroupFixedCount (Q j) g)
    (W : WeierstrassCurve K) [W.IsElliptic]
    (hproper : ∀ (F : IntermediateField ℚ ℂ) [NumberField F] (hF : K≤F),
      K<F → F<L → ∃ M, HasMeromorphicFieldLSeries hF W M ∧ AnalyticAt ℂ M 1) :
    ∃ H, HasMeromorphicFieldLSeries (le_rfl:K≤K) W H := by
  let p (i : ι) := chooseProperField h e W hproper (P i) (hP i)
  let q (j : κ) := chooseProperField h e W hproper (Q j) (hQ j)
  let F (i : ι) := (p i).field
  let E : Option κ→IntermediateField ℚ ℂ := fun j =>
    match j with
    | none => K
    | some j => (q j).field
  letI (i : ι) : NumberField (F i) := (p i).numberField
  letI (j : Option κ) : NumberField (E j) := by
    cases j with
    | none => exact inferInstanceAs (NumberField K)
    | some j => exact (q j).numberField
  have hF (i : ι) : K≤F i := (p i).inclusion
  have hE (j : Option κ) : K≤E j := by
    cases j with
    | none => exact le_rfl
    | some j => exact (q j).inclusion
  have hc : (∑ i ∈ (Finset.univ:Finset ι),((Artin.triv qbar (GK (F i))).ind (hF i)).character) =
      ∑ j ∈ (Finset.univ:Finset (Option κ)),((Artin.triv qbar (GK (E j))).ind (hE j)).character := by
    ext g
    simp only [Finset.sum_apply,Fintype.sum_option]
    have hp (i : ι) :
        ((Artin.triv qbar (GK (F i))).ind (hF i)).character g =
           (subgroupFixedCount (P i) (e (restrictRel h g)) : qbar) :=
      (p i).character g
    have hq (j : κ) :
        ((Artin.triv qbar (GK (E (some j)))).ind (hE (some j))).character g =
           (subgroupFixedCount (Q j) (e (restrictRel h g)) : qbar) :=
      (q j).character g
    have h0 : ((Artin.triv qbar (GK (E none))).ind (hE none)).character g = 1 := by
      change ((Artin.triv qbar (GK K)).ind le_rfl).character g=1
      rw [Artin.character_ind_refl,Artin.character_triv]
      rfl
    simp only [hp,hq,h0]
    exact_mod_cast hrel (e (restrictRel h g))
  obtain ⟨U,hu,hunit,hfactor⟩ :=
    fieldLSeries_permutation_correction_general Finset.univ Finset.univ F E hF hE hc W
  let A : ℂ→ℂ := ∏ i,(p i).continuation
  let B : ℂ→ℂ := ∏ j,(q j).continuation
  have ha : Meromorphic A := fun z =>
    MeromorphicAt.prod fun i _ => (p i).meromorphic.1 z
  have hb : Meromorphic B := fun z =>
    MeromorphicAt.prod fun j _ => (q j).meromorphic.1 z
  refine ⟨A/(U*B),ha.div (hu.mul hb),?_⟩
  intro z hz
  have ha' : A z=∏ i,fieldLSeries (hF i) W z := by
    simp only [A,Finset.prod_apply]
    exact Finset.prod_congr rfl fun i _ => (p i).meromorphic.2 z hz
  have hb' : B z=∏ j,fieldLSeries (hE (some j)) W z := by
    simp only [B,Finset.prod_apply]
    exact Finset.prod_congr rfl fun j _ => (q j).meromorphic.2 z hz
  have hfactor' := hfactor z hz
  rw [Fintype.prod_option] at hfactor'
  change A z/(U z*B z)=fieldLSeries (le_rfl:K≤K) W z
  rw [ha',hb',hfactor']
  have hne : (∏ j,fieldLSeries (hE (some j)) W z) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => fieldLSeries_ne_zero_aux (hE (some j)) W hz
  field_simp [(hunit z (by linarith)).2,hne]

/-- A genuine positive regular-character relation forces the actual
base central order to be nonnegative if the actual top order is
strictly smaller than its trivial-character coefficient. -/
theorem holomorphy_of_positive_regular_relation
    {ι : Type*} [Fintype ι] (P : ι→Subgroup G)
    (hP : ∀ i,P i≠⊥ ∧ P i≠⊤)
    (N : ℕ)
    (hrel : ∀ g : G, subgroupFixedCount (⊥ : Subgroup G) g + N =
      ∑ i,subgroupFixedCount (P i) g)
    (W : WeierstrassCurve K) [W.IsElliptic]
    (hproper : ∀ (F : IntermediateField ℚ ℂ) [NumberField F] (hF : K≤F),
      K<F → F<L → ∃ M, HasMeromorphicFieldLSeries hF W M ∧ AnalyticAt ℂ M 1)
    (M H : ℂ→ℂ)
    (hM : HasMeromorphicFieldLSeries h W M)
    (hH : HasMeromorphicFieldLSeries (le_rfl:K≤K) W H)
    (hm : meromorphicOrderAt M 1 < ((N:ℤ):WithTop ℤ)) :
    ∃ T, HasMeromorphicHasseWeilL W T := by
  let p (i : ι) := chooseProperField h e W hproper (P i) (hP i)
  let F (i : ι) := (p i).field
  let B : Option (Fin N)→IntermediateField ℚ ℂ := fun i => match i with
    | none => L
    | some _ => K
  letI (i : ι) : NumberField (F i) := (p i).numberField
  letI (i : Option (Fin N)) : NumberField (B i) := by
    cases i with
    | none => exact inferInstanceAs (NumberField L)
    | some i => exact inferInstanceAs (NumberField K)
  have hF (i : ι) : K≤F i := (p i).inclusion
  have hB (i : Option (Fin N)) : K≤B i := by
    cases i with
    | none => exact h
    | some i => exact le_rfl
  have hc : (∑ j ∈ (Finset.univ:Finset (Option (Fin N))),
        ((Artin.triv qbar (GK (B j))).ind (hB j)).character) =
      ∑ i ∈ (Finset.univ:Finset ι),((Artin.triv qbar (GK (F i))).ind (hF i)).character := by
    ext g
    simp only [Finset.sum_apply,Fintype.sum_option]
    have hp (i : ι) :
        ((Artin.triv qbar (GK (F i))).ind (hF i)).character g =
           (subgroupFixedCount (P i) (e (restrictRel h g)) : qbar) :=
      (p i).character g
    have h0 (j : Fin N) : ((Artin.triv qbar (GK (B (some j)))).ind (hB (some j))).character g = 1 := by
      change ((Artin.triv qbar (GK K)).ind le_rfl).character g=1
      rw [Artin.character_ind_refl,Artin.character_triv]
      rfl
    have hr : ((Artin.triv qbar (GK (B none))).ind (hB none)).character g =
        (subgroupFixedCount (⊥:Subgroup G) (e (restrictRel h g)):qbar) :=
      actualRegularCharacter h e g
    simp only [hp,h0,hr,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    exact_mod_cast hrel (e (restrictRel h g))
  let MB : Option (Fin N)→ℂ→ℂ := fun i => match i with
    | none => M
    | some _ => H
  have hMB (i : Option (Fin N)) (_ : i∈Finset.univ) :
      HasMeromorphicFieldLSeries (hB i) W (MB i) := by
    cases i with
    | none => exact hM
    | some i => exact hH
  have ho := fieldLSeries_permutation_centralOrder Finset.univ Finset.univ B F hB hF hc W
    MB (fun i => (p i).continuation) hMB (fun i _ => (p i).meromorphic)
  have hsum : 0 ≤ ∑ i,meromorphicOrderAt (p i).continuation 1 :=
    Finset.sum_nonneg fun i _ => (p i).analytic.meromorphicOrderAt_nonneg
  rw [← ho,Fintype.sum_option] at hsum
  change 0 ≤ meromorphicOrderAt M 1 + ∑ _ : Fin N,meromorphicOrderAt H 1 at hsum
  lift meromorphicOrderAt M 1 to ℤ using fieldContinuation_ne_top hM 1 with m hmo
  lift meromorphicOrderAt H 1 to ℤ using fieldContinuation_ne_top hH 1 with n hno
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  have hm' : m<(N:ℤ) := WithTop.coe_lt_coe.mp hm
  have hsum' : 0≤m+(N:ℤ)*n := by exact_mod_cast hsum
  have hn : 0≤n := by
    by_contra! hneg
    have hnle : n≤-1 := by omega
    have hmul : (N:ℤ)*n ≤ (N:ℤ)*(-1) := mul_le_mul_of_nonneg_left hnle (by positivity)
    linarith
  have hnonneg : 0≤meromorphicOrderAt H 1 := by exact_mod_cast hn
  obtain ⟨T,hT,_⟩ :=
    hasMeromorphicHasseWeilL_of_fieldOrder_nonneg le_rfl W H hH hnonneg
  have he : (letI := incAlg (le_rfl:K≤K); W.baseChange K) = W := by ext <;> rfl
  rw [he] at hT
  exact ⟨T,hT⟩

/-- Holomorphy of the genuine quadratic twists over the proper fields,
as an explicit analytic input to the non-solvable descent. This does
not assert general modularity or infer it from separate continuations. -/
def ProperQuadraticTwistHolomorphy (W : WeierstrassCurve K) : Prop :=
  ∀ (F : IntermediateField ℚ ℂ) [NumberField F] (hF : K≤F), K<F → F<L →
    letI := incAlg hF
    ∀ (C : VariableChange F) (A B u : F),
      C • W.baseChange F = shortWeierstrassCurve A B → u≠0 →
      ∃ M,HasMeromorphicHasseWeilL (shortWeierstrassCurve (u^2*A) (u^3*B)) M

/-- The order of the actual quadratic quotient between two prescribed
proper fixed fields is nonnegative. The relative degree is obtained from
their actual subgroup inclusion and relative index. -/
theorem properField_order_le_of_relIndex_two [Finite G]
    (W : WeierstrassCurve K) [W.IsElliptic]
    {S T : Subgroup G} (P : ProperFieldData h e W S) (Q : ProperFieldData h e W T)
    (hle : S≤T) (hidx : S.relIndex T=2)
    (hTwists : ProperQuadraticTwistHolomorphy (L:=L) W) :
    letI := P.numberField; letI := Q.numberField
    fieldCentralOrder Q.meromorphic ≤ fieldCentralOrder P.meromorphic := by
  letI := P.numberField
  letI := Q.numberField
  obtain ⟨hm,d⟩ := fixedIntermediate_relative_degree h e S T hle P.inclusion Q.inclusion
    P.fixedSubgroup Q.fixedSubgroup
  rw [hidx] at d
  letI := incAlg Q.inclusion
  letI := incAlg P.inclusion
  letI := incAlg hm
  letI : IsScalarTower K Q.field P.field := tower_inc Q.inclusion hm
  letI : FiniteDimensional Q.field P.field := Module.finite_of_finrank_eq_succ d
  let WQ := W.baseChange Q.field
  let WP := W.baseChange P.field
  have hbase : WQ.baseChange P.field = WP := by ext <;> rfl
  have hPmer : HasMeromorphicHasseWeilL (WQ.baseChange P.field) P.continuation := by
    rw [hbase]
    exact ⟨P.meromorphic.1,P.analytic,P.meromorphic.2⟩
  have hQmer : HasMeromorphicHasseWeilL WQ Q.continuation :=
    ⟨Q.meromorphic.1,Q.analytic,Q.meromorphic.2⟩
  obtain ⟨C,A,B,u,s,g,hW,hu,hs,hsg,ho⟩ :=
    exists_quadratic_central_order_presentation d WQ
  obtain ⟨F,hF⟩ := hTwists Q.field Q.inclusion Q.strictBase Q.strictTop C A B u hW hu
  have hsum := ho P.continuation Q.continuation F hPmer hQmer hF
  apply WithTop.coe_le_coe.mp
  rw [coe_fieldCentralOrder Q.meromorphic,coe_fieldCentralOrder P.meromorphic,hsum]
  have hn := hF.2.1.meromorphicOrderAt_nonneg
  simpa only [add_zero] using
    add_le_add_left hn (meromorphicOrderAt Q.continuation 1)

/-- The genuine completed L-series reflection law over each proper
intermediate field, with the root sign equal to the base sign raised
to its actual extension degree. Completion factors must be central
analytic units. -/
def ProperDegreeReflection (W : WeierstrassCurve K) : Prop :=
  ∀ (F : IntermediateField ℚ ℂ) [NumberField F] (hF : K≤F),
    K<F → F<L → ∀ H T : ℂ→ℂ,
    HasMeromorphicFieldLSeries (le_rfl:K≤K) W H →
    HasMeromorphicFieldLSeries hF W T →
    letI := incAlg hF
    ∃ (Q R : ℂ→ℂ) (w : ℂ),
      AnalyticAt ℂ Q 1 ∧ Q 1≠0 ∧ AnalyticAt ℂ R 1 ∧ R 1≠0 ∧
      (∀ᶠ z in 𝓝[≠] (1:ℂ), (Q*H) (2-z)=w*(Q*H) z) ∧
      (∀ᶠ z in 𝓝[≠] (1:ℂ), (R*T) (2-z)=w^(Module.finrank K F)*(R*T) z)

end TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction
