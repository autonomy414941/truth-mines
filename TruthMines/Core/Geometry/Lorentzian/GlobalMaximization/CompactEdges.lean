module

public import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.Subdivision
public import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.AffinePieces

/-! # Compact weighted normal chords

Each cell has a compact vertex domain in the given compact set. The
closed genuine normal-cone relation cuts out a compact subset of the
pair space. Its continuous graph records the exact attainable local
proper time. Finite unions and finite compositions of these compact
weighted relations remain compact. No discretization of vertices or
causal curves is involved.
-/

@[expose] public noncomputable section
open Set
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable {G : LorentzianMetric 𝓘(ℝ,E) M} {T : TimeOrientation G}
variable {D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _)}

namespace NormalCell
variable (C : NormalCell D T) (K : Set M)

/-- Include the pair of compact vertex domains in the genuine normal
region's pair space. -/
def vertexPair (z : C.core K × C.core K) : C.normal.region × C.normal.region :=
  (⟨z.1.1,C.core_subset_region K z.1.2⟩,⟨z.2.1,C.core_subset_region K z.2.2⟩)

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem vertexPair_continuous : Continuous (C.vertexPair K) :=
  ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
    ((continuous_subtype_val.comp continuous_snd).subtype_mk _)

/-- Endpoint pair with its true normal radial proper time. -/
def weightedChord (z : C.core K × C.core K) : M × M × ℝ :=
  (z.1.1,z.2.1,C.normal.radialTime (G := G) (C.vertexPair K z))

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem weightedChord_continuous : Continuous (C.weightedChord K) :=
  (continuous_subtype_val.comp continuous_fst).prodMk
    ((continuous_subtype_val.comp continuous_snd).prodMk
      (C.normal.radialTime_continuous.comp (C.vertexPair_continuous K)))

/-- The exact weighted causal relation of one cell. -/
def edges : Set (M × M × ℝ) :=
  C.weightedChord K '' ((C.vertexPair K) ⁻¹' C.normal.causalPairs T)

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem edges_compact (hK : IsCompact K) : IsCompact (C.edges K) := by
  let : CompactSpace (C.core K) := isCompact_iff_compactSpace.mp (C.core_compact hK)
  have closed := C.normal.isClosed_causalPairs T |>.preimage (C.vertexPair_continuous K)
  exact closed.isCompact.image (C.weightedChord_continuous K)

/-- Every graph edge is realized by a genuine ambient causal path of
the exact weight. -/
theorem edge_realization (met : G.toPseudoRiemannianMetric.Compatible D)
    (tor : D.torsion = 0) {e : M × M × ℝ} (he : e ∈ C.edges K) :
    ∃ P : T.CausalChainWithin univ e.1 e.2.1, P.IsPiecewiseAffine D ∧ P.length = e.2.2 := by
  obtain ⟨z,hz,rfl⟩ := he
  exact C.normal.affine_realizer met tor (C.vertexPair K z).1 (C.vertexPair K z).2 hz

/-- The normal chord bounds the length of any path between two vertices
of this cell, since the cell captures the entire path. -/
theorem edge_dominates (met : G.toPseudoRiemannianMetric.Compatible D)
    (tor : D.torsion = 0) {p q : M} (hp : p ∈ C.core K) (hq : q ∈ C.core K)
    (P : T.CausalChainWithin univ p q) :
    ∃ w : ℝ, (p,q,w) ∈ C.edges K ∧ P.length ≤ w := by
  let z : C.core K × C.core K := (⟨p,hp⟩,⟨q,hq⟩)
  let R := C.normal
  let P' := P.confine (C.capture hp.2 hq.2 P)
  let x := (C.vertexPair K z).1
  let y := (C.vertexPair K z).2
  have hP : T.CausalWithin R.region x.1 y.1 := P'.causalWithin
  have cone := (R.causalPairs_iff T met tor (x,y)).2 hP
  refine ⟨R.radialTime (G := G) (x,y),⟨z,cone,rfl⟩,?_⟩
  exact (P.length_confine _).symm.le.trans (R.chain_bound T met tor x y P')

end NormalCell

namespace WeightedPaths
variable [T2Space M]

/-- Compact weighted paths of an exact number of edges, by continuous
composition of matching adjacent endpoints. The zero-edge path is a
genuine diagonal vertex of the given compact set. -/
def exact (K : Set M) (A : Set (M × M × ℝ)) : ℕ → Set (M × M × ℝ)
  | 0 => (fun x : M => (x,x,(0:ℝ))) '' K
  | n+1 => (fun z : (M × M × ℝ) × (M × M × ℝ) =>
      (z.1.1,z.2.2.1,z.1.2.2+z.2.2.2)) ''
      ((exact K A n ×ˢ A) ∩ {z | z.1.2.1 = z.2.1})

theorem exact_compact {K : Set M} {A : Set (M × M × ℝ)}
    (hK : IsCompact K) (hA : IsCompact A) (n : ℕ) : IsCompact (exact K A n) := by
  induction n with
  | zero =>
    simp only [exact]
    exact hK.image (continuous_id.prodMk (continuous_id.prodMk continuous_const))
  | succ n ih =>
    simp only [exact]
    have closed : IsClosed {z : (M × M × ℝ) × (M × M × ℝ) | z.1.2.1 = z.2.1} :=
      isClosed_eq (continuous_fst.comp (continuous_snd.comp continuous_fst))
        (continuous_fst.comp continuous_snd)
    exact ((ih.prod hA).inter_right closed).image
      ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
          ((continuous_snd.comp (continuous_snd.comp continuous_fst)).add
            (continuous_snd.comp (continuous_snd.comp continuous_snd)))))

/-- The compact weighted relation for at most the indicated number of
edges. -/
def bounded (K : Set M) (A : Set (M × M × ℝ)) (n : ℕ) : Set (M × M × ℝ) :=
  ⋃ k : Fin (n+1), exact K A k.1

theorem bounded_compact {K : Set M} {A : Set (M × M × ℝ)}
    (hK : IsCompact K) (hA : IsCompact A) (n : ℕ) : IsCompact (bounded K A n) :=
  isCompact_iUnion (fun k => exact_compact hK hA k.1)

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
/-- Every finite weighted path is realized by concatenating the actual
causal paths for its edges. -/
theorem realize_exact {K : Set M} {A : Set (M × M × ℝ)}
    (realize : ∀ e ∈ A, ∃ P : T.CausalChainWithin univ e.1 e.2.1,
      P.IsPiecewiseAffine D ∧ P.length = e.2.2)
    (n : ℕ) {e : M × M × ℝ} (he : e ∈ exact K A n) :
    ∃ P : T.CausalChainWithin univ e.1 e.2.1, P.IsPiecewiseAffine D ∧ P.length = e.2.2 := by
  induction n generalizing e with
  | zero =>
    obtain ⟨x,hx,rfl⟩ := he
    exact ⟨.nil x (mem_univ _),by simp only [TimeOrientation.CausalChainWithin.IsPiecewiseAffine],
      by simp only [TimeOrientation.CausalChainWithin.length]⟩
  | succ n ih =>
    obtain ⟨z,⟨hz,eq⟩,rfl⟩ := he
    rcases z with ⟨⟨p,m,w⟩,⟨m',q,t⟩⟩
    change m = m' at eq
    subst m'
    obtain ⟨P,gP,hP⟩ := ih hz.1
    obtain ⟨Q,gQ,hQ⟩ := realize _ hz.2
    exact ⟨P.append Q,P.isPiecewiseAffine_append Q gP gQ,
      by rw [TimeOrientation.CausalChainWithin.length_append,hP,hQ]⟩

end WeightedPaths
end TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
