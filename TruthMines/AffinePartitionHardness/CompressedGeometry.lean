import TruthMines.AffinePartitionHardness.Transfer
import TruthMines.AffinePartitionHardness.Optimum

set_option autoImplicit false

namespace AffinePartitionCompressedGeometry
open AffinePartitionCore AffinePartitionTruthTable AffinePartitionTransfer
  AffinePartitionGeometry AffinePartitionMixed AffinePartitionGraphBridge AffinePartitionOptimum

def bitsOf {n : Nat} (v : Vec n) : List Bool := List.ofFn v

theorem bitsOf_width {n : Nat} (v : Vec n) : (bitsOf v).length = n := by
  simp [bitsOf]

theorem bitsOf_inj {n : Nat} {v w : Vec n} (h : bitsOf v = bitsOf w) : v = w := by
  funext i
  have hv : i.val < (bitsOf v).length := by simp [bitsOf]
  have hw : i.val < (bitsOf w).length := by simp [bitsOf]
  have he : (bitsOf v)[i.val]'hv = (bitsOf w)[i.val]'hw := by
    congr
  simpa [bitsOf,List.getElem_ofFn] using he

theorem bitsOf_add {n : Nat} (v w : Vec n) : bitsOf (plus v w) = xorVector (bitsOf v) (bitsOf w) := by
  induction n with
  | zero => simp [bitsOf,xorVector,List.ofFn_zero]
  | succ n ih =>
    unfold bitsOf
    rw [List.ofFn_succ (f := plus v w),List.ofFn_succ (f := v),List.ofFn_succ (f := w)]
    simp only [xorVector, plus]
    have h := ih (fun i => v i.succ) (fun i => w i.succ)
    exact congrArg (fun xs => (v 0 ^^ w 0) :: xs) h

theorem bitsOf_xor4 {n : Nat} (a b c d : Vec n) :
    bitsOf (xor4 a b c d) = xorFour (bitsOf a) (bitsOf b) (bitsOf c) (bitsOf d) := by
  unfold xor4 xorFour
  rw [bitsOf_add,bitsOf_add,bitsOf_add]

theorem zero_bits {n : Nat} : (bitsOf (@zeroVec n)).any id = false := by
  cases h : (bitsOf (@zeroVec n)).any id with
  | false => rfl
  | true =>
    obtain ⟨b,hb,ht⟩ := List.any_eq_true.mp h
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp hb
    simp [zeroVec] at hi
    exact ht.symm.trans hi

theorem bits_zero_iff {n : Nat} (v : Vec n) : (bitsOf v).any id = false ↔ v = zeroVec := by
  constructor
  · intro h
    funext i
    cases hi : v i with
    | false => rfl
    | true =>
      have hm : v i ∈ bitsOf v := List.mem_ofFn.mpr ⟨i,rfl⟩
      have hh := (List.any_eq_true (p := id)).mpr ⟨v i,hm,hi⟩
      change (bitsOf v).any id = true at hh
      rw [h] at hh
      contradiction
  · rintro rfl
    exact zero_bits

def MarkedPlaneProperty (xs : List (List Bool)) (mark : List Bool → Bool) : Prop :=
  ∀ a b c d, a ∈ xs → b ∈ xs → c ∈ xs → d ∈ xs →
    FourDistinct a b c d → (xorFour a b c d).any id = false →
    tag (mark a) + tag (mark b) + tag (mark c) + tag (mark d) = 1

theorem transfer_marks (xs : List (List Bool)) (mark : List Bool → Bool)
    (f : List Bool → List Bool) (hplane : HasPlaneTest f xs)
    (hm : MarkedPlaneProperty xs mark) :
    MarkedPlaneProperty (xs.map f) (fun p => mark (preimageOn f xs p)) := by
  intro a b c d ha hb hc hd hne hz
  obtain ⟨ha',hae⟩ := preimageOn_spec f xs a ha
  obtain ⟨hb',hbe⟩ := preimageOn_spec f xs b hb
  obtain ⟨hc',hce⟩ := preimageOn_spec f xs c hc
  obtain ⟨hd',hde⟩ := preimageOn_spec f xs d hd
  let g := preimageOn f xs
  change f (g a) = a at hae
  change f (g b) = b at hbe
  change f (g c) = c at hce
  change f (g d) = d at hde
  have hg : FourDistinct (g a) (g b) (g c) (g d) := by
    unfold FourDistinct at hne ⊢
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hne
    exact ⟨fun he => h1 (hae.symm.trans ((congrArg f he).trans hbe)),
      fun he => h2 (hae.symm.trans ((congrArg f he).trans hce)),
      fun he => h3 (hae.symm.trans ((congrArg f he).trans hde)),
      fun he => h4 (hbe.symm.trans ((congrArg f he).trans hce)),
      fun he => h5 (hbe.symm.trans ((congrArg f he).trans hde)),
      fun he => h6 (hce.symm.trans ((congrArg f he).trans hde))⟩
  exact hm (g a) (g b) (g c) (g d) ha' hb' hc' hd' hg (by
    rw [← hplane (g a) ha' (g b) hb' (g c) hc' (g d) hd',hae,hbe,hce,hde]
    exact hz)

/-- A fixed-width support with one marked point on every four-point
plane contains no injective affine three-frame. -/
theorem no_three_frame_of_marks {n : Nat} (xs : List (List Bool)) (mark : List Bool → Bool)
    (h : MarkedPlaneProperty xs mark) (o u v w : Vec n)
    (hin : ∀ s, bitsOf (atFrame o u v w s) ∈ xs)
    (hinj : ∀ ⦃a b⦄, atFrame o u v w a = atFrame o u v w b → a = b) : False := by
  apply no_injective_three_frame o u v w (fun z => mark (bitsOf z))
    (fun z => bitsOf z ∈ xs) hin ?_ hinj
  intro a b c d ha hb hc hd hne hz
  exact h _ _ _ _ ha hb hc hd (frameDistinct bitsOf (fun {_ _} he => bitsOf_inj he) a b c d hne)
    (by rw [← bitsOf_xor4,hz]; exact zero_bits)

theorem no_new_three_frame {n : Nat} (xs : List (List Bool)) (mark : List Bool → Bool)
    (f : List Bool → List Bool) (hplane : HasPlaneTest f xs)
    (hmarked : MarkedPlaneProperty xs mark) (o u v w : Vec n)
    (hin : ∀ s, bitsOf (atFrame o u v w s) ∈ xs.map f)
    (hinj : ∀ ⦃a b⦄, atFrame o u v w a = atFrame o u v w b → a = b) : False :=
  no_three_frame_of_marks (xs.map f) (fun p => mark (preimageOn f xs p))
    (transfer_marks xs mark f hplane hmarked) o u v w hin hinj


def graphBits {n : Nat} (G : GraphCoordinates n) (vertices : List Nat) : List (List Bool) :=
  (pointLabels n vertices).map (fun p => bitsOf (point G p))

noncomputable def markBits {n : Nat} (G : GraphCoordinates n) (vertices : List Nat)
    (x : List Bool) : Bool := by
  classical
  exact decide (∃ v ∈ vertices, bitsOf (vertexPoint G v) = x)

theorem markBits_agrees {n : Nat} (G : GraphCoordinates n) (vertices : List Nat) (x : Vec n) :
    markBits G vertices (bitsOf x) = markedPoint G (fun v => v ∈ vertices) x := by
  classical
  unfold markBits markedPoint
  congr 1
  apply propext
  constructor
  · rintro ⟨v,hv,he⟩
    exact ⟨v,hv,bitsOf_inj he⟩
  · rintro ⟨v,hv,he⟩
    exact ⟨v,hv,congrArg bitsOf he⟩

theorem graph_bits_marks {n : Nat} (G : GraphCoordinates n) (vertices : List Nat)
    (hthree : ∀ v ∈ vertices, rowCount (vertexPoint G v) = 3) (hno : NoCliqueFour G) :
    MarkedPlaneProperty (graphBits G vertices) (markBits G vertices) := by
  have hp (b : List Bool) (hb : b ∈ graphBits G vertices) :
      ∃ x : Vec n, encodedSupport G (fun v => v ∈ vertices) x ∧ bitsOf x = b := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
    exact ⟨point G p,⟨p,(pointLabels_valid n vertices p).mp hp,rfl⟩,rfl⟩
  intro a b c d ha hb hc hd hne hz
  obtain ⟨av,ha',rfl⟩ := hp a ha
  obtain ⟨bv,hb',rfl⟩ := hp b hb
  obtain ⟨cv,hc',rfl⟩ := hp c hc
  obtain ⟨dv,hd',rfl⟩ := hp d hd
  have hne' : FourDistinct av bv cv dv := by
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hne
    exact ⟨fun he => h1 (congrArg bitsOf he),fun he => h2 (congrArg bitsOf he),
      fun he => h3 (congrArg bitsOf he),fun he => h4 (congrArg bitsOf he),
      fun he => h5 (congrArg bitsOf he),fun he => h6 (congrArg bitsOf he)⟩
  rw [← bitsOf_xor4] at hz
  rw [markBits_agrees,markBits_agrees,markBits_agrees,markBits_agrees]
  exact every_plane_one_vertex G _ hthree hno av bv cv dv ha' hb' hc' hd' hne' ((bits_zero_iff _).mp hz)

theorem compressed_graph_no_three_frame {n : Nat} (G : GraphCoordinates n)
    (vertices : List Nat) (hthree : ∀ v ∈ vertices, rowCount (vertexPoint G v) = 3)
    (hno : NoCliqueFour G) (hne : graphBits G vertices ≠ []) :
    ∃ rs : List (List Bool),
      (tableOf rs.length ((graphBits G vertices).map (rowImage rs))).length ≤
        2 * ((graphBits G vertices).length^2 + (graphBits G vertices).length^4) ∧
      (∀ k, AdmissibleCost (graphBits G vertices) k ↔
        AdmissibleCost ((graphBits G vertices).map (rowImage rs)) k) ∧
      (∀ o u v w : Vec rs.length,
        (∀ s, bitsOf (atFrame o u v w s) ∈ (graphBits G vertices).map (rowImage rs)) →
        (∀ ⦃a b⦄, atFrame o u v w a = atFrame o u v w b → a = b) → False) := by
  have hw : ∀ a ∈ graphBits G vertices, a.length = n := by
    intro a ha
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha
    exact bitsOf_width _
  obtain ⟨rs,hlen,hpair,hplane⟩ := polynomial_table_compression n (graphBits G vertices) hne hw
  exact ⟨rs,hlen,fun k => partition_cost_invariant (rowImage rs) _ n k hw hpair hplane,
    fun o u v w hin hi => no_new_three_frame _ (markBits G vertices) _ hplane
      (graph_bits_marks G vertices hthree hno) o u v w hin hi⟩

#print axioms compressed_graph_no_three_frame
#print axioms no_new_three_frame
#print axioms transfer_marks
#print axioms bitsOf_xor4

end AffinePartitionCompressedGeometry
