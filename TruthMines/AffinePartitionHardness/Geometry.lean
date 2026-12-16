import Std

set_option autoImplicit false

namespace AffinePartitionGeometry

abbrev Vec (n : Nat) := Fin n → Bool

def zeroVec {n : Nat} : Vec n := fun _ => false

def plus {n : Nat} (a b : Vec n) : Vec n := fun i => a i ^^ b i

def xor4 {n : Nat} (a b c d : Vec n) : Vec n :=
  plus (plus a b) (plus c d)

def FourDistinct {α : Type} (a b c d : α) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

def square {n : Nat} (a u v : Vec n) (s t : Bool) : Vec n :=
  fun i => a i ^^ (s && u i) ^^ (t && v i)

theorem squareCorners {n : Nat} (a u v : Vec n) :
    xor4 (square a u v false false) (square a u v true false)
      (square a u v false true) (square a u v true true) = zeroVec := by
  funext i
  simp only [xor4, plus, square, zeroVec]
  cases a i <;> cases u i <;> cases v i <;> decide

/-- Over F₂ four distinct points are exactly a nondegenerate square
if and only if their coordinatewise XOR is zero. -/
theorem affine_plane_iff {n : Nat} (a b c d : Vec n)
    (hd : FourDistinct a b c d) :
    xor4 a b c d = zeroVec ↔ ∃ u v : Vec n,
      u ≠ zeroVec ∧ v ≠ zeroVec ∧ u ≠ v ∧
      a = square a u v false false ∧ b = square a u v true false ∧
      c = square a u v false true ∧ d = square a u v true true := by
  constructor
  · intro h
    let u := plus a b
    let v := plus a c
    have ha : a = square a u v false false := by
      funext i
      simp [square]
    have hb : b = square a u v true false := by
      funext i
      simp only [square, u, v, plus]
      cases a i <;> cases b i <;> simp
    have hc : c = square a u v false true := by
      funext i
      simp only [square, u, v, plus]
      cases a i <;> cases c i <;> simp
    have hh : d = square a u v true true := by
      funext i
      have hi := congrFun h i
      simp only [square, u, v, xor4, plus, zeroVec] at hi ⊢
      generalize a i = aa, b i = bb, c i = cc, d i = dd at hi ⊢
      cases aa <;> cases bb <;> cases cc <;> cases dd <;> simp at hi ⊢
    refine ⟨u,v,?_,?_,?_,ha,hb,hc,hh⟩
    · intro hu
      apply hd.1
      rw [hb, hu]
      funext i
      simp [square, zeroVec]
    · intro hv
      apply hd.2.1
      rw [hc, hv]
      funext i
      simp [square, zeroVec]
    · intro huv
      apply hd.2.2.2.1
      rw [hb,hc,huv]
      funext i
      simp [square]
  · rintro ⟨u,v,_,_,_,ha,hb,hc,hh⟩
    calc
      xor4 a b c d =
          xor4 (square a u v false false) (square a u v true false)
               (square a u v false true) (square a u v true true) :=
        congrArg (fun q => xor4 q b c d) ha |>.trans <|
          congrArg (fun q => xor4 (square a u v false false) q c d) hb |>.trans <|
          congrArg (fun q => xor4 (square a u v false false) (square a u v true false) q d) hc |>.trans <|
          congrArg (fun q => xor4 (square a u v false false) (square a u v true false)
            (square a u v false true) q) hh
      _ = zeroVec := squareCorners a u v

def atFrame {n : Nat} (o u v w : Vec n) (s : Bool × Bool × Bool) : Vec n :=
  fun i => o i ^^ (s.1 && u i) ^^ (s.2.1 && v i) ^^ (s.2.2 && w i)

def tag (b : Bool) : Nat := if b then 1 else 0

theorem frameDistinct {α β : Type} (f : α → β)
    (injective : ∀ ⦃a b⦄, f a = f b → a = b)
    (a b c d : α) (h : FourDistinct a b c d) :
    FourDistinct (f a) (f b) (f c) (f d) := by
  unfold FourDistinct at h ⊢
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h
  exact ⟨fun e => h1 (injective e), fun e => h2 (injective e),
    fun e => h3 (injective e), fun e => h4 (injective e),
    fun e => h5 (injective e), fun e => h6 (injective e)⟩

/-- A defined three-flat frame cannot be injective if every contained
square has exactly one marked point. This uses the four genuine square
cuts x=0, x=1, y=0, and x+y=0, not an abstract plane assumption. -/
theorem no_injective_three_frame {n : Nat} (o u v w : Vec n)
    (marked : Vec n → Bool) (inSupport : Vec n → Prop)
    (inside : ∀ s, inSupport (atFrame o u v w s))
    (planeMarked : ∀ a b c d, inSupport a → inSupport b → inSupport c → inSupport d →
      FourDistinct a b c d → xor4 a b c d = zeroVec →
      tag (marked a) + tag (marked b) + tag (marked c) + tag (marked d) = 1)
    (injective : ∀ ⦃a b⦄, atFrame o u v w a = atFrame o u v w b → a = b) : False := by
  let f := atFrame o u v w
  have m (a b c d : Bool × Bool × Bool) (h : FourDistinct a b c d)
      (hz : xor4 (f a) (f b) (f c) (f d) = zeroVec) :
      tag (marked (f a)) + tag (marked (f b)) + tag (marked (f c)) +
      tag (marked (f d)) = 1 :=
    planeMarked _ _ _ _ (inside a) (inside b) (inside c) (inside d)
      (frameDistinct f injective a b c d h) hz
  have h0 := m (false,false,false) (false,false,true) (false,true,false) (false,true,true)
    (by unfold FourDistinct; decide) (by
      funext i
      simp only [f,atFrame,xor4,plus,zeroVec]
      cases o i <;> cases u i <;> cases v i <;> cases w i <;> decide)
  have h1 := m (true,false,false) (true,false,true) (true,true,false) (true,true,true)
    (by unfold FourDistinct; decide) (by
      funext i
      simp only [f,atFrame,xor4,plus,zeroVec]
      cases o i <;> cases u i <;> cases v i <;> cases w i <;> decide)
  have h2 := m (false,false,false) (false,false,true) (true,false,false) (true,false,true)
    (by unfold FourDistinct; decide) (by
      funext i
      simp only [f,atFrame,xor4,plus,zeroVec]
      cases o i <;> cases u i <;> cases v i <;> cases w i <;> decide)
  have h3 := m (false,false,false) (false,false,true) (true,true,false) (true,true,true)
    (by unfold FourDistinct; decide) (by
      funext i
      simp only [f,atFrame,xor4,plus,zeroVec]
      cases o i <;> cases u i <;> cases v i <;> cases w i <;> decide)
  omega


def pairBlocks {α : Type} : List α → List (List α)
  | [] => []
  | [a] => [[a]]
  | a :: b :: rest => [a,b] :: pairBlocks rest

theorem pairBlocks_flatten {α : Type} (xs : List α) :
    (pairBlocks xs).flatten = xs := by
  match xs with
  | [] => rfl
  | [_] => rfl
  | a :: b :: xs => simp [pairBlocks, pairBlocks_flatten xs]

theorem pairBlocks_length {α : Type} (xs : List α) :
    (pairBlocks xs).length = (xs.length + 1) / 2 := by
  match xs with
  | [] => simp [pairBlocks]
  | [_] => simp [pairBlocks]
  | a :: b :: xs =>
    simp only [pairBlocks, List.length_cons, pairBlocks_length xs]
    omega

theorem pairBlocks_valid {α : Type} (xs : List α) :
    ∀ b ∈ pairBlocks xs, b.length = 1 ∨ b.length = 2 := by
  match xs with
  | [] => simp [pairBlocks]
  | [_] => simp [pairBlocks]
  | a :: b :: xs =>
    intro z hz
    simp only [pairBlocks, List.mem_cons] at hz
    rcases hz with rfl | hz
    · simp
    · exact pairBlocks_valid xs z hz

theorem length_fixed_blocks {α : Type} (bs : List (List α)) (k : Nat)
    (h : ∀ b ∈ bs, b.length = k) : bs.flatten.length = bs.length * k := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
    rw [h b (by simp), ih (fun z hz => h z (by simp [hz]))]
    omega

def ValidBlock {α : Type} (planeOk : List α → Prop) (b : List α) : Prop :=
  b.length = 1 ∨ b.length = 2 ∨ (b.length = 4 ∧ planeOk b)

/-- Append actual pairs and at most one singleton to any selected packing
of four-point planes, represented by a permutation with a residual list. -/
theorem build_partition {α : Type} (planeOk : List α → Prop)
    (points rest : List α) (planes : List (List α))
    (h : ∀ b ∈ planes, b.length = 4 ∧ planeOk b)
    (hp : (planes.flatten ++ rest).Perm points) :
    ∃ blocks : List (List α), blocks.flatten.Perm points ∧
      (∀ b ∈ blocks, ValidBlock planeOk b) ∧
      blocks.length + planes.length = (points.length + 1) / 2 := by
  refine ⟨planes ++ pairBlocks rest, ?_, ?_, ?_⟩
  · simpa [List.flatten_append, pairBlocks_flatten] using hp
  · intro b hb
    rcases List.mem_append.mp hb with hp | hr
    · exact Or.inr (Or.inr (h b hp))
    · exact (pairBlocks_valid rest b hr).elim Or.inl (fun h2 => Or.inr (Or.inl h2))
  · have hlen := hp.length_eq
    rw [List.length_append, length_fixed_blocks planes 4 (fun b hb => (h b hb).1)] at hlen
    rw [List.length_append, pairBlocks_length]
    omega

def countFour {α : Type} (blocks : List (List α)) : Nat :=
  blocks.countP (fun b => b.length == 4)

theorem partition_lower {α : Type} (blocks : List (List α))
    (h : ∀ b ∈ blocks, b.length = 1 ∨ b.length = 2 ∨ b.length = 4) :
    blocks.flatten.length ≤ 2 * (blocks.length + countFour blocks) := by
  induction blocks with
  | nil => simp
  | cons b bs ih =>
    have hb := h b (by simp)
    have hbs := ih (fun z hz => h z (by simp [hz]))
    simp only [List.flatten_cons, List.length_append, List.length_cons, countFour,
      List.countP_cons, beq_iff_eq] at hbs ⊢
    rcases hb with h1 | h2 | h4
    · simp [h1] at hbs ⊢ <;> omega
    · simp [h2] at hbs ⊢ <;> omega
    · simp [h4] at hbs ⊢ <;> omega

/-- Exact optimum at the level of geometric point lists once the maximum
plane packing is supplied, expressed without subtraction or division of
signed quantities. -/
theorem maximum_packing_gives_optimum {α : Type} (planeOk : List α → Prop)
    (points rest : List α) (planes : List (List α))
    (h : ∀ b ∈ planes, b.length = 4 ∧ planeOk b)
    (hp : (planes.flatten ++ rest).Perm points)
    (hmax : ∀ blocks : List (List α), blocks.flatten.Perm points →
      (∀ b ∈ blocks, ValidBlock planeOk b) →
      countFour blocks ≤ planes.length) :
    (∃ blocks : List (List α), blocks.flatten.Perm points ∧
      (∀ b ∈ blocks, ValidBlock planeOk b) ∧
      blocks.length + planes.length = (points.length + 1) / 2) ∧
    (∀ blocks : List (List α), blocks.flatten.Perm points →
      (∀ b ∈ blocks, ValidBlock planeOk b) →
      (points.length + 1) / 2 ≤ blocks.length + planes.length) := by
  refine ⟨build_partition planeOk points rest planes h hp, ?_⟩
  intro blocks hpp hv
  have hm := hmax blocks hpp hv
  have hl := partition_lower blocks (fun b hb => by
    rcases hv b hb with h1 | h2 | h4
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h4.1))
  rw [hpp.length_eq] at hl
  omega

#print axioms maximum_packing_gives_optimum
#print axioms affine_plane_iff
#print axioms no_injective_three_frame

end AffinePartitionGeometry
