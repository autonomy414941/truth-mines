module

public import TruthMines.Results.EDSFixedAlphabet.Blocks.BlockRepresentation

@[expose] public section

namespace TruthMines.EDS.BlockAction
open RankBlocks GreenQuotient
variable {K V S : Type*} [Field K] [AddCommGroup V] [Module K V] [Monoid S]
  [FiniteDimensional K V]
variable (R : S →* Module.End K V) {r : ℕ}
variable (hm : ∀ x : S, R x≠0 → r≤rk R x)

instance blockFinite [Finite S] : Finite (Block R r) := by unfold Block; infer_instance

omit [FiniteDimensional K V] in
theorem block_vector (b : Block R r) : ∃ v ∈ blockSub R b.val, v≠0 := by
  let p := rep R b
  obtain ⟨u,hu⟩ : ∃ u : V, R p.val u ≠ 0 := by
    by_contra! h
    exact p.property.1 (by ext u; simpa using h u)
  exact ⟨_,sub_rg R p (sig_rep R b) ⟨u,rfl⟩,hu⟩

include hm in
theorem block_direct [Finite S] [Fintype (Block R r)]
    (ir : Irred R) (inj : Function.Injective R) (ds : IdempotentClosureDS S)
    (v : Block R r → V) (hv : ∀ b, v b ∈ blockSub R b.val) (h0 : ∑ b, v b=0)
    (b : Block R r) : v b=0 := by
  classical
  apply common_kernel R hm ir (rep R b)
  intro t
  by_cases H : t∈b.val
  · have h := congrArg (R t.val) h0
    rw [map_sum,map_zero] at h
    have eq : ∑ c, R t.val (v c)=R t.val (v b) := by
      apply Finset.sum_eq_single b
      · intro c _ hcb
        exact kill_other R t c.val (fun hc => hcb (source_unique R hm ir inj ds t c b hc H)) (hv c)
      · simp
    rwa [eq] at h
  · exact kill_other R t b.val H (hv b)

include hm in
theorem block_count [Finite S] [Fintype (Block R r)] (ir : Irred R) (inj : Function.Injective R)
    (ds : IdempotentClosureDS S) : Fintype.card (Block R r) ≤ Module.finrank K V := by
  classical
  choose v hv hn using block_vector (r:=r) R
  have H : LinearIndependent K v := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    have z := block_direct R hm ir inj ds (fun b => a b • v b)
      (fun b => (blockSub R b.val).smul_mem (a b) (hv b)) ha i
    exact (smul_eq_zero.mp z).resolve_right (hn i)
  exact H.fintype_card_le_finrank

omit [FiniteDimensional K V] in
theorem choose_rank [Finite S] [Nontrivial V] :
    ∃ k : ℕ, (∀ x : S, R x≠0 → k≤rk R x) ∧ Nonempty (Probe R k) := by
  classical
  let X := {x : S | R x≠0}
  have hx : (1 : S)∈X := by change R 1≠0; simp
  obtain ⟨x,h,H⟩ := Set.exists_min_image X (rk R) (Set.toFinite _) ⟨1,hx⟩
  exact ⟨_,H,⟨⟨x,h,rfl⟩⟩⟩

end TruthMines.EDS.BlockAction

namespace TruthMines.EDS
open GreenQuotient RankBlocks BlockAction
universe u v w
variable {K : Type u} {V : Type v} {S : Type w} [Field K] [AddCommGroup V] [Module K V] [Monoid S]
  [FiniteDimensional K V]

/-- All data are on one boolean-labeled incidence partition, with no assumption
of a special letter, diagonalizable internal matrices, or equal block dimensions. -/
structure IrreducibleBlockData (R : S →* Module.End K V) where
  I : Type*
  [fin : Fintype I]
  width : @Fintype.card I fin ≤ Module.finrank K V
  U : I → Submodule K V
  span : (⨆ i, U i)=⊤
  direct_sum : ∀ v : I→V, (∀ i, v i ∈ U i) → (∑ i, v i)=0 → ∀ i, v i=0
  step : S → I → Option I
  unit : ∀ i, step 1 i=some i
  multiply : ∀ s t i, step (s*t) i=(step t i).bind (step s)
  partial_inj : ∀ s i j k, step s i=some k → step s j=some k → i=j
  maps : ∀ s i j, step s i=some j → Submodule.map (R s) (U i) ≤ U j
  kills : ∀ s i, step s i=none → U i ≤ LinearMap.ker (R s)
  zero_step : ∀ s, R s=0 → ∀ i, step s i=none
  one_image : ∀ i, ∃ s : S, R s≠0 ∧ LinearMap.range (R s) ≤ U i

noncomputable def data_faithful [Finite S] [Nontrivial V] (R : S →* Module.End K V)
    (ir : Irred R) (inj : Function.Injective R) (ds : IdempotentClosureDS S) : IrreducibleBlockData R := by
  classical
  let k := Classical.choose (choose_rank R)
  have hs := Classical.choose_spec (choose_rank R)
  let hm : ∀ x : S, R x≠0 → k≤rk R x := hs.1
  let p : Probe R k := Classical.choice hs.2
  letI : Fintype (Block R k) := Fintype.ofFinite _
  exact { I := Block R k, fin := inferInstance, width := block_count R hm ir inj ds,
          U := fun b => blockSub R b.val, span := total_span R hm ir p,
          direct_sum := block_direct R hm ir inj ds, step := step R hm,
          unit := step_one R hm, multiply := step_multiply R hm ir,
          partial_inj := step_injective R hm ir inj ds,
          maps := maps_block R hm ir, kills := kills_block R hm ir,
          zero_step := by
            intro s h i; apply (eval_none R hm _ _).mpr; rw [map_mul,h,zero_mul],
          one_image := fun i => ⟨(rep R i).val, (rep R i).property.1, sub_rg R _ (sig_rep R i)⟩ }

/-- The end-to-end algebraic bridge uses only the usual invariant-subspace
definition and EDS of the original finite monoid, even for nonfaithful modules. -/
noncomputable def irreducible_block_data [Finite S] [Nontrivial V] (R : S →* Module.End K V)
    (ir : Irred R) (ds : IdempotentClosureDS S) : IrreducibleBlockData R := by
  classical
  let f := R.mrangeRestrict
  let T := MonoidHom.mrange R
  let inc := T.subtype
  letI : Finite T := Finite.of_surjective f R.mrangeRestrict_surjective
  have irr : Irred inc := by
    intro U hu
    apply ir U
    intro s v hv
    exact hu (f s) v hv
  let D := data_faithful inc irr Subtype.val_injective (eds_surjective f R.mrangeRestrict_surjective ds)
  exact { I := D.I, fin := D.fin, width := D.width,
          U := D.U, span := D.span, direct_sum := D.direct_sum,
          step := fun s i => D.step (f s) i,
          unit := by simpa only [map_one] using D.unit,
          multiply := fun s t i => by simpa only [map_mul] using D.multiply (f s) (f t) i,
          partial_inj := fun s => D.partial_inj (f s),
          maps := fun s => D.maps (f s), kills := fun s => D.kills (f s),
          zero_step := fun s => D.zero_step (f s),
          one_image := by
            intro i
            obtain ⟨a,ha,hr⟩ := D.one_image i
            obtain ⟨s,rfl⟩ := R.mrangeRestrict_surjective a
            exact ⟨s,ha,hr⟩ }

theorem has_irreducible_block_data [Finite S] [Nontrivial V] (R : S →* Module.End K V)
    (ir : Irred R) (ds : IdempotentClosureDS S) : Nonempty (IrreducibleBlockData.{u,v,w,v} R) :=
  ⟨irreducible_block_data R ir ds⟩

end TruthMines.EDS
