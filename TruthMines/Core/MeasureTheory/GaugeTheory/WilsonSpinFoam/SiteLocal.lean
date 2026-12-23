module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSpinFoam.WilsonPartition
public import TruthMines.Core.MeasureTheory.GaugeTheory.IrreducibleSpinNetworkBasis

/-!
# The site-local spin-foam dual partition function

The lattice-site factors of equations (3.10)–(3.12) in Oeckl and Pfeiffer
(https://arxiv.org/abs/hep-th/0008095) use one orthonormal intertwiner label
per link. For each link a basis coordinate at its origin multiplies a conjugated
coordinate at its destination.
The corner sums in each factor are independent of all other sites. This is
a reindexing even when two or all four corners lie at the same lattice site.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators Matrix InnerProductSpace

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSpinFoam.SiteLocal

open CompactGraph SU2WilsonBessel WilsonGradient

/-- Expand the full link projector into rank-one intertwiner components. -/
theorem projector_eq_basis {E V G : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]
    [Group G] [TopologicalSpace G] (a : E → IrrepClass G) (s t : E → V) (v : V)
    (i j : VertexSlot a s t v) :
    invariantProjectorEntry a s t v i j =
      ∑ k, (vertexInvariantBasis s t a v k).1 i * star ((vertexInvariantBasis s t a v k).1 j) := by
  let B := vertexInvariantBasis s t a v
  let Z := vertexInvariantSpace a s t v
  let basis := EuclideanSpace.basisFun (VertexSlot a s t v) ℂ j
  let ev : EuclideanSpace ℂ (VertexSlot a s t v) →ₗ[ℂ] ℂ :=
    (LinearMap.proj i).comp (WithLp.linearEquiv 2 ℂ (VertexSlot a s t v → ℂ)).toLinearMap
  change ev (Z.starProjection basis) = _
  rw [B.starProjection_eq_sum_rankOne]
  simp only [sum_apply, map_sum]
  apply Finset.sum_congr rfl fun k _ => ?_
  change ev (⟪(B k).1, basis⟫_ℂ • (B k).1) = _
  rw [map_smul]
  change ⟪(B k).1, basis⟫_ℂ * (B k).1 i = _
  simp [basis, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right, B, mul_comm]

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
def origin (l : Link4D L) := l.1
def dest (l : Link4D L) := shiftSite l.1 l.2
/-- The actual lattice site of a corner in a positively oriented plaquette. -/
def pos (q : Plaquette4D L × Fin 4) : Site4D L :=
  let p := q.1
  ![p.1.1, shiftSite p.1.1 p.1.2.1, shiftSite (shiftSite p.1.1 p.1.2.1) p.1.2.2,
    shiftSite p.1.1 p.1.2.2] q.2
abbrev b (k : Fin 4) (f : Plaquette4D L) := plaquetteEdge f k
abbrev S := src (b (L := L) 2) (b 3)
abbrev T := tgt (b (L := L) 0) (b 1)
abbrev I (v : Link4D L) := VertexIncidence (S (L := L)) T v
def rowOcc {v : Link4D L} : I v → Plaquette4D L × Fin 4
  | .inl ⟨.inl f,_⟩ => (f,0)
  | .inl ⟨.inr f,_⟩ => (f,1)
  | .inr ⟨.inl f,_⟩ => (f,3)
  | .inr ⟨.inr f,_⟩ => (f,0)

def colOcc {v : Link4D L} : I v → Plaquette4D L × Fin 4
  | .inl ⟨.inl f,_⟩ => (f,1)
  | .inl ⟨.inr f,_⟩ => (f,2)
  | .inr ⟨.inl f,_⟩ => (f,2)
  | .inr ⟨.inr f,_⟩ => (f,3)

omit [∀ μ, NeZero (L μ)] in
theorem row_loc {v : Link4D L} (h : I v) : pos (rowOcc h) = origin v := by
  rcases h with ⟨e, rfl⟩ | ⟨e,rfl⟩ <;> cases e <;> rfl

omit [∀ μ, NeZero (L μ)] in
theorem col_loc {v : Link4D L} (h : I v) : pos (colOcc h) = dest v := by
  rcases h with ⟨e, rfl⟩ | ⟨e,rfl⟩ <;> cases e
  · rfl
  · rfl
  · exact shiftSite_comm _ _ _
  · rfl

abbrev spinAt (j : Plaquette4D L → ℕ) (f : Plaquette4D L) := spinDualEquiv (j f)
/-- Magnetic labels on corners situated at this site, including multiplicities. -/
abbrev colors (j : Plaquette4D L → ℕ) (x : Site4D L) :=
  ∀ q : {q : Plaquette4D L × Fin 4 // pos q = x}, Fin (spinAt j q.1.1).dimension
noncomputable instance instFintypeColors (j : Plaquette4D L → ℕ) (x : Site4D L) : Fintype (colors j x) := by
  classical
  unfold colors
  infer_instance

/-- One orthonormal invariant intertwiner label per physical link. -/
abbrev linkChoice (j : Plaquette4D L → ℕ) :=
  ∀ l : Link4D L, LocalBasisIndex (strands (spinAt j)) S T l
abbrev linkB (j : Plaquette4D L → ℕ) (v : Link4D L) := vertexInvariantBasis S T (strands (spinAt j)) v

/-- Regroup all face corners by their physical lattice site. -/
def bySite (j : Plaquette4D L → ℕ) :
    (∀ f, corners (spinAt j f)) ≃ ∀ x, colors j x where
  toFun i _ q := ![(i q.1.1).1,(i q.1.1).2.1,(i q.1.1).2.2.1,(i q.1.1).2.2.2] q.1.2
  invFun y f := (y _ ⟨(f,0),rfl⟩,y _ ⟨(f,1),rfl⟩,y _ ⟨(f,2),rfl⟩,y _ ⟨(f,3),rfl⟩)
  left_inv _ := rfl
  right_inv y := by
    funext x q
    rcases q with ⟨⟨f,k⟩,rfl⟩
    fin_cases k <;> rfl

def localRow (j : Plaquette4D L → ℕ) (v : Link4D L) (y : colors j (origin v)) :
    VertexSlot (strands (spinAt j)) S T v := fun c =>
  Fin.cast (by rcases c with ⟨e,h⟩|⟨e,h⟩ <;> cases e <;> rfl) (y ⟨rowOcc c,row_loc c⟩)

def localCol (j : Plaquette4D L → ℕ) (v : Link4D L) (y : colors j (dest v)) :
    VertexSlot (strands (spinAt j)) S T v := fun c =>
  Fin.cast (by rcases c with ⟨e,h⟩|⟨e,h⟩ <;> cases e <;> rfl) (y ⟨colOcc c,col_loc c⟩)

omit [∀ μ, NeZero (L μ)] in
private theorem localRow_bySite (j : Plaquette4D L → ℕ) (v : Link4D L) (i : ∀ f, corners (spinAt j f)) :
    localRow j v (bySite j i (origin v)) =
      slot (spinAt j) (b 0) (b 1) (b 2) (b 3) (rows (spinAt j) i) v := by
  funext c
  rcases c with ⟨e,h⟩|⟨e,h⟩ <;> cases e <;> rfl

omit [∀ μ, NeZero (L μ)] in
private theorem localCol_bySite (j : Plaquette4D L → ℕ) (v : Link4D L) (i : ∀ f, corners (spinAt j f)) :
    localCol j v (bySite j i (dest v)) =
      slot (spinAt j) (b 0) (b 1) (b 2) (b 3) (cols (spinAt j) i) v := by
  funext c
  rcases c with ⟨e,h⟩|⟨e,h⟩ <;> cases e <;> rfl

private theorem overFibers {V X : Type*} [Fintype V] [Fintype X] [DecidableEq X]
    (o : V → X) (Y : X → Type*) (m : ∀ v, Y (o v) → ℂ) (y : ∀ x, Y x) :
    (∏ x, ∏ l : {l : V // o l = x}, m l.1 (l.2.symm ▸ y x)) = ∏ l, m l (y (o l)) := by
  classical
  calc
    _ = ∏ x, ∏ l : {l : V // o l = x}, m l.1 (y (o l.1)) := by
      apply Finset.prod_congr rfl fun x _ => ?_
      apply Finset.prod_congr rfl fun l _ => ?_
      rcases l with ⟨v,rfl⟩
      rfl
    _ = _ := by
      rw [← Fintype.prod_sigma']
      exact (Equiv.sigmaFiberEquiv o).prod_comp (fun v => m v (y (o v)))

def atOrigin (j : Plaquette4D L → ℕ) (k : linkChoice j) (v : Link4D L) (y : colors j (origin v)) : ℂ :=
  (linkB j v (k v)).1 (localRow j v y)

def atDest (j : Plaquette4D L → ℕ) (k : linkChoice j) (v : Link4D L) (y : colors j (dest v)) : ℂ :=
  star ((linkB j v (k v)).1 (localCol j v y))

def localWeight (j : Plaquette4D L → ℕ) (k : linkChoice j) (x : Site4D L) (y : colors j x) : ℂ :=
  (∏ l : {l : Link4D L // origin l = x}, atOrigin j k l.1 (l.2.symm ▸ y)) *
    (∏ l : {l : Link4D L // dest l = x}, atDest j k l.1 (l.2.symm ▸ y))

/-- The local constraint C(x): sum only over the corner indices of x. -/
def siteFactor (j : Plaquette4D L → ℕ) (k : linkChoice j) (x : Site4D L) : ℂ :=
  ∑ y : colors j x, localWeight j k x y

private theorem product_localWeight (j : Plaquette4D L → ℕ) (k : linkChoice j) (y : ∀ x, colors j x) :
    (∏ x, localWeight j k x (y x)) =
      ∏ v, atOrigin j k v (y (origin v)) * atDest j k v (y (dest v)) := by
  simp only [localWeight, Finset.prod_mul_distrib]
  rw [overFibers origin (colors j) (atOrigin j k) y, overFibers dest (colors j) (atDest j k) y]

/-- Site factorization of the whole projector contraction (equations (3.10)–(3.12)). -/
theorem contraction_eq_site_sum (j : Plaquette4D L → ℕ) :
    contraction (spinAt j) (b 0) (b 1) (b 2) (b 3) =
      ∑ k : linkChoice j, ∏ x, siteFactor j k x := by
  classical
  unfold contraction
  simp_rw [projector_eq_basis, Fintype.prod_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl fun k _ => ?_
  calc
    _ = ∑ i : (∀ f, corners (spinAt j f)), ∏ x, localWeight j k x (bySite j i x) := by
      apply Finset.sum_congr rfl fun i _ => ?_
      rw [product_localWeight]
      simp only [atOrigin, atDest, linkB, localRow_bySite, localCol_bySite]
    _ = ∑ y : (∀ x, colors j x), ∏ x, localWeight j k x (y x) :=
      (bySite j).sum_comp (fun y => ∏ x, localWeight j k x (y x))
    _ = _ := by simp only [siteFactor, Fintype.prod_sum]

/-- The dual contribution of a face coloring after resolving each link projector
into individual intertwiners. There is no group integral or global corner sum. -/
def siteTerm (β : ℝ) (j : Plaquette4D L → ℕ) : ℂ :=
  ((∏ p, faceWeight β (j p) : ℝ) : ℂ) *
    ∑ k : linkChoice j, ∏ x : Site4D L, siteFactor j k x

theorem foamTerm_eq_siteTerm (β : ℝ) (j : Plaquette4D L → ℕ) :
    foamTerm β j = siteTerm β j := by
  change _ * contraction (spinAt j) (b 0) (b 1) (b 2) (b 3) = _ * _
  rw [contraction_eq_site_sum]

/-- Oeckl–Pfeiffer Theorem 3.1, equation (3.12), for the native periodic
four-dimensional SU(2) Wilson action. Sum over face irreps and over actual
link-intertwiner labels, with one factor per lattice site. The outer sum
(after performing the finite intertwiner sums) converges absolutely. -/
theorem wilson_site_duality (β : ℝ) (hβ : 0 < β) :
    HasSum (siteTerm (L := L) β) ((partitionFunction 2 L β : ℝ) : ℂ) ∧
      Summable (fun j : Plaquette4D L → ℕ => ‖siteTerm β j‖) := by
  have he : foamTerm (L := L) β = siteTerm (L := L) β := funext (foamTerm_eq_siteTerm β)
  rw [← he]
  exact wilson_spin_foam_duality (L := L) β hβ

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSpinFoam.SiteLocal
