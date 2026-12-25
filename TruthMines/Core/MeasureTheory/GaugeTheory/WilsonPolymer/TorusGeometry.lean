module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.HaarActivity
public import TruthMines.Core.MeasureTheory.GaugeTheory.Wegner.LatticeCochains

/-! # Exact tilings of rectangular periodic four-dimensional lattices

The open interaction domain of a block removes precisely plaquettes
which cross a block boundary. The positive link coordinates of
different blocks are disjoint, and the surviving plaquettes have
their genuine native holonomies under restriction. All periods
are positive; thin blocks and unequal anisotropic periods are allowed.
-/
@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set MeasureTheory ProbabilityTheory
open scoped BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.Wegner
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonGradient

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer

variable {K L : Fin 4→ℕ} [∀ i,NeZero (K i)] [∀ i,NeZero (L i)]

abbrev blockPeriods (K L : Fin 4→ℕ) : Fin 4→ℕ := fun i=>K i*L i

instance blockPeriods_neZero (i : Fin 4) : NeZero (blockPeriods K L i) := ⟨Nat.mul_ne_zero
  (NeZero.ne (K i)) (NeZero.ne (L i))⟩

def blockCoordinate (i : Fin 4) (t : ZMod (K i)) (x : ZMod (L i)) :
    Fin (blockPeriods K L i) :=
  finProdFinEquiv (⟨t.val,ZMod.val_lt t⟩,⟨x.val,ZMod.val_lt x⟩)

/-- Embed the sites of one rectangular block into a larger commensurate
torus. The native order of coordinates is retained. -/
def blockSite (t : Site4D K) (x : Site4D L) : Site4D (blockPeriods K L) :=
  fun i=>((blockCoordinate i (t i) (x i)).val:ℕ)

private theorem val_blockSite (t : Site4D K) (x : Site4D L) (i : Fin 4) :
    (blockSite t x i).val=(x i).val+L i*(t i).val := by
  rw [blockSite,ZMod.val_natCast_of_lt (blockCoordinate i (t i) (x i)).isLt]
  rfl

private theorem blockSite_pair_injective :
    Function.Injective (fun tx : Site4D K × Site4D L=>blockSite tx.1 tx.2) := by
  intro a b hab
  have h (i : Fin 4) :
      ((a.1 i).val,(a.2 i).val)=((b.1 i).val,(b.2 i).val) := by
    have hval := congrArg (fun y : Site4D (blockPeriods K L)=>(y i).val) hab
    rw [val_blockSite,val_blockSite] at hval
    have he : blockCoordinate i (a.1 i) (a.2 i)=blockCoordinate i (b.1 i) (b.2 i) :=
      Fin.ext hval
    have hi := finProdFinEquiv.injective he
    exact congrArg (fun p : Fin (K i) × Fin (L i)=>(p.1.val,p.2.val)) hi
  exact Prod.ext (funext fun i=>ZMod.val_injective _ (congrArg Prod.fst (h i)))
    (funext fun i=>ZMod.val_injective _ (congrArg Prod.snd (h i)))

private theorem blockSite_shift (t : Site4D K) (x : Site4D L) (i : Fin 4)
    (hi : (x i).val+1<L i) :
    blockSite t (shiftSite x i)=shiftSite (blockSite t x) i := by
  funext j
  by_cases hj : j=i
  · subst j
    have hleft := val_blockSite t (shiftSite x i) i
    have hright : (blockSite t x i).val+1<blockPeriods K L i := by
      rw [val_blockSite]
      have ht := (ZMod.val_lt (t i))
      have hb := Nat.mul_le_mul_left (L i) (Nat.succ_le_of_lt ht)
      rw [Nat.mul_succ,Nat.mul_comm (L i) (K i)] at hb
      dsimp [blockPeriods]
      omega
    apply ZMod.val_injective _
    rw [hleft,val_shiftSite_self_of_lt hi,val_shiftSite_self_of_lt hright,val_blockSite]
    omega
  · rw [show shiftSite (blockSite t x) i j=blockSite t x j by simp [shiftSite,Function.update_of_ne hj]]
    simp [blockSite,shiftSite,Function.update_of_ne hj]

/-- True native positive link embedding for one block. -/
def blockLink (t : Site4D K) (e : Link4D L) : Link4D (blockPeriods K L) :=
  (blockSite t e.1,e.2)

private theorem blockLink_pair_injective :
    Function.Injective (fun te : Site4D K × Link4D L=>blockLink te.1 te.2) := by
  intro a b h
  have hs : (a.1,a.2.1)=(b.1,b.2.1) := blockSite_pair_injective
    (show blockSite a.1 a.2.1=blockSite b.1 b.2.1 from congrArg Prod.fst h)
  have h₁ : a.1=b.1 := congrArg (fun p : Site4D K × Site4D L=>p.1) hs
  have h₂ : a.2.1=b.2.1 := congrArg Prod.snd hs
  have h₃ : a.2.2=b.2.2 := congrArg (fun e : Link4D (blockPeriods K L)=>e.2) h
  exact Prod.ext h₁ (Prod.ext h₂ h₃)

/-- The actual plaquette embedding, preserving both positive axes. -/
def blockFace (t : Site4D K) (p : Plaquette4D L) : Plaquette4D (blockPeriods K L) :=
  ⟨(blockSite t p.val.1,p.val.2),p.property⟩

theorem blockFace_pair_injective :
    Function.Injective (fun tp : Site4D K × Plaquette4D L=>blockFace tp.1 tp.2) := by
  intro a b h
  have h' := congrArg Subtype.val h
  have hs : (a.1,a.2.val.1)=(b.1,b.2.val.1) := blockSite_pair_injective
    (show blockSite a.1 a.2.val.1=blockSite b.1 b.2.val.1 from congrArg Prod.fst h')
  have h₁ : a.1=b.1 := congrArg (fun p : Site4D K × Site4D L=>p.1) hs
  have h₂ : a.2.val.1=b.2.val.1 := congrArg Prod.snd hs
  have h₃ : a.2.val.2=b.2.val.2 := congrArg
    (fun e : Site4D (blockPeriods K L) × Fin 4 × Fin 4=>e.2) h'
  exact Prod.ext h₁ (Subtype.ext (Prod.ext h₂ h₃))

def blockFaceEmbedding (t : Site4D K) : Plaquette4D L ↪ Plaquette4D (blockPeriods K L) :=
  ⟨blockFace t,fun p q h=>congrArg Prod.snd (show (t,p)=(t,q) from
    blockFace_pair_injective h)⟩

/-- The native plaquettes which do not wrap around their block, in
either of their two actual oriented axes. -/
def openFaces (L : Fin 4→ℕ) [∀ i,NeZero (L i)] : Finset (Plaquette4D L) :=
  Finset.univ.filter (fun p=>(p.val.1 p.val.2.1).val+1<L p.val.2.1 ∧
    (p.val.1 p.val.2.2).val+1<L p.val.2.2)

theorem mem_openFaces {p : Plaquette4D L} :
    p∈openFaces L ↔ (p.val.1 p.val.2.1).val+1<L p.val.2.1 ∧
    (p.val.1 p.val.2.2).val+1<L p.val.2.2 := by
  simp [openFaces]

/-- Each of the four genuine boundary link occurrences of a retained
plaquette is the embedded native link, with the correct native shift. -/
theorem blockFace_edge (t : Site4D K) {p : Plaquette4D L} (hp : p∈openFaces L)
    (i : Fin 4) :
    plaquetteEdge (blockFace t p) i=blockLink t (plaquetteEdge p i) := by
  obtain ⟨hμ,hν⟩ := mem_openFaces.mp hp
  fin_cases i <;> simp [plaquetteEdge,blockFace,blockLink,blockSite_shift t _ _ hμ,
    blockSite_shift t _ _ hν]

/-- Native link restriction of the genuine large-volume configuration. -/
def blockRestriction {N : ℕ} (t : Site4D K) (U : GaugeConfig N (blockPeriods K L)) :
    GaugeConfig N L := fun e=>U (blockLink t e)

theorem continuous_blockRestriction {N : ℕ} (t : Site4D K) :
    Continuous (blockRestriction (N:=N) (L:=L) t) :=
  continuous_pi fun e=>continuous_apply (blockLink t e)

theorem blockFace_holonomy {N : ℕ} (t : Site4D K) {p : Plaquette4D L} (hp : p∈openFaces L)
    (U : GaugeConfig N (blockPeriods K L)) :
    plaquetteHolonomy U (blockFace t p)=plaquetteHolonomy (blockRestriction t U) p := by
  obtain ⟨hμ,hν⟩ := mem_openFaces.mp hp
  unfold plaquetteHolonomy blockFace blockRestriction blockLink
  rw [blockSite_shift t _ _ hμ,blockSite_shift t _ _ hν]

/-- Product Haar restricted to a block is exactly native product Haar,
including its unused boundary links. This uses independence of the
large torus link coordinates and their true Haar marginals. -/
theorem measurePreserving_blockRestriction (N : ℕ) (t : Site4D K) :
    MeasurePreserving (blockRestriction (N:=N) (L:=L) t)
      (configHaar N (blockPeriods K L)) (configHaar N L) := by
  have hPi : iIndepFun (fun e (U : GaugeConfig N (blockPeriods K L))=>U e)
      (configHaar N (blockPeriods K L)) := by
    unfold configHaar
    exact iIndepFun_pi (X:=fun _=>id) (fun _=>aemeasurable_id)
  have hi : Function.Injective (blockLink (L:=L) t) :=
    fun e f h=>congrArg Prod.snd (show (t,e)=(t,f) from blockLink_pair_injective h)
  have hMap := (hPi.precomp hi).map_fun_eq_pi_map
    (fun e=>(measurable_pi_apply (blockLink t e)).aemeasurable)
  refine ⟨(continuous_blockRestriction t).measurable,?_⟩
  change Measure.map (fun U e=>U (blockLink t e)) (configHaar N (blockPeriods K L))=configHaar N L
  rw [hMap]
  unfold configHaar
  congr 1
  funext e
  exact (measurePreserving_eval (fun _ : Link4D (blockPeriods K L)=>sunHaar N) (blockLink t e)).map_eq

/-- The face set in a specified block in the larger torus. -/
def retainedBlock (t : Site4D K) : Finset (Plaquette4D (blockPeriods K L)) :=
  (openFaces L).map (blockFaceEmbedding t)

/-- Across distinct blocks none of the retained faces coincide. -/
theorem disjoint_retainedBlock {t s : Site4D K} (h : t≠s) :
    Disjoint (retainedBlock (L:=L) t) (retainedBlock s) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨a,ha,he⟩ := Finset.mem_map.mp hp
  obtain ⟨b,hb,hf⟩ := Finset.mem_map.mp hq
  exact h (congrArg Prod.fst (show (t,a)=(s,b) from
    blockFace_pair_injective (show blockFace t a=blockFace s b from he.trans hf.symm)))

/-- Across distinct blocks the actual retained link supports are
disjoint, not just the face labels. -/
theorem disjoint_retainedLinks {t s : Site4D K} (h : t≠s) :
    Disjoint (occupiedLinks (retainedBlock (L:=L) t)) (occupiedLinks (retainedBlock s)) := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  obtain ⟨p,hp,i,hi⟩ := mem_occupiedLinks.mp he
  obtain ⟨q,hq,j,hj⟩ := mem_occupiedLinks.mp hf
  obtain ⟨a,ha,hae⟩ := Finset.mem_map.mp hp
  obtain ⟨b,hb,hbe⟩ := Finset.mem_map.mp hq
  change blockFace t a=p at hae
  change blockFace s b=q at hbe
  rw [←hae,blockFace_edge t ha] at hi
  rw [←hbe,blockFace_edge s hb] at hj
  exact h (congrArg Prod.fst (show (t,plaquetteEdge a i)=(s,plaquetteEdge b j) from
    blockLink_pair_injective (hi.trans hj.symm)))

/-- All retained plaquettes of the partition into native blocks. -/
def retainedFaces (K L : Fin 4→ℕ) [∀ i,NeZero (K i)] [∀ i,NeZero (L i)] :
    Finset (Plaquette4D (blockPeriods K L)) :=
  Finset.univ.biUnion (retainedBlock (K:=K) (L:=L))

/-- Site count, with an exact multiplicative law under tiling. -/
def siteVolume (L : Fin 4→ℕ) [∀ i,NeZero (L i)] : ℕ := Fintype.card (Site4D L)

theorem siteVolume_pos (L : Fin 4→ℕ) [∀ i,NeZero (L i)] : 0<siteVolume L :=
  Fintype.card_pos_iff.mpr ⟨0⟩

theorem siteVolume_eq_prod (L : Fin 4→ℕ) [∀ i,NeZero (L i)] :
    siteVolume L=∏ i,L i := by
  simp [siteVolume,Fintype.card_pi,ZMod.card]

theorem siteVolume_mul :
    siteVolume (blockPeriods K L)=siteVolume K*siteVolume L := by
  rw [siteVolume_eq_prod,siteVolume_eq_prod,siteVolume_eq_prod,←Finset.prod_mul_distrib]

theorem card_retainedFaces :
    (retainedFaces K L).card=siteVolume K*(openFaces L).card := by
  classical
  rw [retainedFaces,Finset.card_biUnion]
  · simp [retainedBlock,siteVolume]
  · exact fun t _ s _ h=>disjoint_retainedBlock h

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer
