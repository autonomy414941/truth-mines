/-
Adapted from Danil Pokulevskii, E160Upper/Nested.lean (Apache-2.0).
Source revision and changes are documented in NOTICE.md.
-/
module

public import TruthMines.Results.ProgressionColors.Digits
public import TruthMines.Results.ProgressionColors.LocalLabels
public import TruthMines.Results.ProgressionColors.GeometryGlue
public import TruthMines.Results.ProgressionColors.IntegerBlock

/-!
# Excluding nested monochromatic pairs in the digit box

The inner pair now stores only the long record on the chosen blocks,
while every possible outer pair stores the short record on all blocks.
-/

@[expose] public section

namespace TruthMines.Results.ProgressionColors
open Finset Real
open scoped Classical
noncomputable section

variable {q D k m n S T L F B ℓ : ℕ} {δ C : ℝ}

def boxPoint (x : Fin D → Fin q) : Fin D → ℝ := fun i => (x i).val

def scaledBox (q : ℕ)
    (V : (Fin D → ℝ) →ₗ[ℝ] (Fin m → Fin n → ℝ))
    (W : Fin T → ℝ) (s : Fin T) (x : Fin D → Fin q) (j : Fin m) :
    EuclideanSpace ℝ (Fin n) :=
  euclid (fun i => V (boxPoint x) j i / W s)

/-- The only property of the two records needed after locating a deep block. -/
def BlockRecords (p t k : ℕ) (U V : Type) : Prop :=
  ∃ (I : Vec p t → U) (O : Vec p t → V),
    ∀ x y z w g : Vec p t, integral x k → integral y k → integral z k →
      (∀ j, y j = x j + g j) → (∀ j, z j = y j + g j) → (∀ j, w j = z j + g j) →
      I y = I z → O x = O w → ∀ i, g i = 0

abbrev Tagged (S T m L F B ℓ : ℕ) (U V : Type) :=
  Fin S → (Fin T → Fin L × (Fin m → Fin F × Fin (2*B))) ×
    (Fin ℓ → Fin m × U) × (Fin m → V)

abbrev PairPalette (S T m L F B ℓ p t a b d k : ℕ) :=
  Tagged S T m L F B ℓ (FullInner p t a d k) (FullOuter p t b k)

theorem nested_records {p t : ℕ} {U Y : Type}
    (hnp : n = p*t) (hqD : q*D ≤ 2^(4*k)) (hr : BlockRecords p t k U Y)
    (V : Fin S → (Fin D → ℝ) →ₗ[ℝ] (Fin m → Fin n → ℝ))
    (W : Fin T → ℝ) (hk : 0 < k) (hD : 0 < D) (_hn : 0 < n)
    (hδ : (1/10000:ℝ) * (1/(k:ℝ)^2) ≤ δ) (hle : δ ≤ 1)
    (hZ : ∀ b (x : Fin D → Fin q) j i, ∃ z : ℤ,
        V b (boxPoint x) j i * √(D:ℝ) = z)
    (hV : ∀ b z j i, (∀ a, |z a| ≤ (q:ℝ)) → |V b z j i| ≤ q*√(D:ℝ))
    (hmix : ∀ h : Fin D → ℝ, 1 ≤ ∑ a, h a ^ 2 → ∑ a, h a ^ 2 ≤ (D:ℝ)*(q:ℝ)^2 →
      ∃ b s, ∃ J : Finset (Fin m), m ≤ 32*J.card ∧ ∀ j ∈ J,
        (δ*n ≤ ∑ i, (V b h j i / W s)^2) ∧ ((∑ i, (V b h j i / W s)^2) ≤ C))
    (hlab : ∀ b, Nonempty (LocalLabels (scaledBox q (V b) W)
      √((1-δ)*n) √((1-δ/2)*n) √(n:ℝ) (√(n:ℝ)+3*√C) L F B ℓ)) :
    ∃ g : (Fin D → Fin q) → Tagged S T m L F B ℓ U Y, AvoidsNested g := by
  let lab := fun b => Classical.choice (hlab b)
  let e : (Fin p × Fin t) ≃ Fin n := Fintype.equivFinOfCardEq (by simp [hnp])
  let raw (b : Fin S) (v : Fin D → ℝ) (j : Fin m) : Vec p t :=
    fun i => V b v j (e i) * √(D:ℝ)
  obtain ⟨I,O,hIO⟩ := hr
  have bound (b) (x : Fin D → Fin q) (j) : integral (raw b (boxPoint x) j) k := by
    intro i
    refine ⟨hZ b x j (e i),?_⟩
    have hu : ∀ a, |boxPoint x a| ≤ (q:ℝ) := by
      intro a
      unfold boxPoint
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact Nat.cast_le.mpr (x a).isLt.le
    unfold raw
    rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
    refine (mul_le_mul_of_nonneg_right (hV b _ j _ hu) (sqrt_nonneg _)).trans ?_
    rw [mul_assoc, mul_self_sqrt (by positivity)]
    exact_mod_cast hqD
  let g : (Fin D → Fin q) → Tagged S T m L F B ℓ U Y :=
    fun x b =>
      (fun s => (lab b).coarse s x,
       fun l => ((lab b).list x l,I (raw b (boxPoint x) ((lab b).list x l))),
       fun j => O (raw b (boxPoint x) j))
  have hpos : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  refine ⟨g, ?_⟩
  intro x y z w h hlo hhi hx hy hz ex ey
  obtain ⟨b,s,J,hJ,hmoderate⟩ := hmix h hlo hhi
  have ax : boxPoint y = boxPoint x + h := funext hx
  have ay : boxPoint z = boxPoint y + h := funext hy
  have az : boxPoint w = boxPoint z + h := funext hz
  have tr₁ (j i) : V b (boxPoint y) j i = V b (boxPoint x) j i + V b h j i := by
    rw [ax, map_add]; rfl
  have tr₂ (j i) : V b (boxPoint z) j i = V b (boxPoint y) j i + V b h j i := by
    rw [ay, map_add]; rfl
  have tr₃ (j i) : V b (boxPoint w) j i = V b (boxPoint x) j i + 3*V b h j i := by
    rw [az,map_add, Pi.add_apply, Pi.add_apply,tr₂,tr₁]
    ring
  have scaled₁ (j i) : V b (boxPoint y) j i / W s =
      V b (boxPoint x) j i / W s + V b h j i / W s := by rw [tr₁, add_div]
  have scaled₃ (j i) : V b (boxPoint w) j i / W s =
      V b (boxPoint x) j i / W s + 3*(V b h j i / W s) := by rw [tr₃]; ring
  have sameCode : (lab b).coarse s x = (lab b).coarse s w :=
    congrFun (congrArg Prod.fst (congrFun ex b)) s
  let t := ((lab b).coarse s x).1
  have severe : m ≤ 32 * #{j | ∃ v ∈ (lab b).centres s t j,
        dist (scaledBox q (V b) W s y j) v ≤ √((1-δ)*n)} := by
    refine hJ.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro j hj
    obtain ⟨hl,hu⟩ := hmoderate j hj
    have d : dist (scaledBox q (V b) W s x j) (scaledBox q (V b) W s w j) ≤ 3*√C :=
      outer_gap (fun i => V b (boxPoint x) j i / W s) (fun i => V b (boxPoint w) j i / W s)
        (fun i => V b h j i / W s) (scaled₃ j) hu
    obtain ⟨v,hv,hxv,hwv⟩ := (lab b).same s x w j sameCode
      (show dist _ _ + √(n:ℝ) ≤ √(n:ℝ)+3*√C by linarith)
    refine mem_filter.mpr ⟨mem_univ _,v,hv,?_⟩
    exact inner_distance (fun i => V b (boxPoint x) j i / W s)
      (fun i => V b (boxPoint y) j i / W s) (fun i => V b (boxPoint w) j i / W s)
      (fun i => v i) (fun i => V b h j i / W s) (scaled₁ j) (scaled₃ j)
      hxv hwv hpos.le hle hl
  obtain ⟨l,v,hv,hv'⟩ := (lab b).hit s y t severe
  let j := (lab b).list y l
  have listEq : j = (lab b).list z l :=
    congrArg (fun u => (u.2.1 l).1) (congrFun ey b)
  have ih : I (raw b (boxPoint y) j) = I (raw b (boxPoint z) ((lab b).list z l)) :=
    congrArg (fun u => (u.2.1 l).2) (congrFun ey b)
  rw [← listEq] at ih
  have oh : O (raw b (boxPoint x) j) = O (raw b (boxPoint w) j) :=
    congrArg (fun u => u.2.2 j) (congrFun ex b)
  have hz0 := hIO _ _ _ (raw b (boxPoint w) j) (raw b h j)
    (bound b x j) (bound b y j) (bound b z j)
    (fun i => by unfold raw; rw [tr₁,add_mul])
    (fun i => by unfold raw; rw [tr₂,add_mul])
    (fun i => by unfold raw; rw [az,map_add]; simp [add_mul]) ih oh
  have same : scaledBox q (V b) W s y j = scaledBox q (V b) W s x j := by
    apply congrArg euclid
    funext i
    obtain ⟨i,rfl⟩ := e.surjective i
    have he : V b h j (e i) = 0 :=
      (mul_eq_zero.mp (hz0 i)).resolve_right (by positivity)
    rw [tr₁,he,add_zero]
  have hnear : dist (scaledBox q (V b) W s y j) v ≤ √((1-δ)*n) := hv'
  rw [same] at hnear
  exact ((lab b).good s x j v hv).not_ge (hnear.trans (sqrt_le_sqrt
    (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))))

theorem nested_palette {p t a b d : ℕ}
    (hp : 0 < p) (ht : 2 ≤ t) (hd : p ≤ t*d) (hnp : n = p*t)
    (hnle : n ≤ 2^k) (hqD : q*D ≤ 2^(4*k))
    (hs : Selector.Scores p a b ((16:ℝ)*t^4)⁻¹)
    (V : Fin S → (Fin D → ℝ) →ₗ[ℝ] (Fin m → Fin n → ℝ))
    (W : Fin T → ℝ) (hk : 0 < k) (hD : 0 < D) (_hn : 0 < n)
    (hδ : (1/10000:ℝ) * (1/(k:ℝ)^2) ≤ δ) (hle : δ ≤ 1)
    (hZ : ∀ b (x : Fin D → Fin q) j i, ∃ z : ℤ,
        V b (boxPoint x) j i * √(D:ℝ) = z)
    (hV : ∀ b z j i, (∀ a, |z a| ≤ (q:ℝ)) → |V b z j i| ≤ q*√(D:ℝ))
    (hmix : ∀ h : Fin D → ℝ, 1 ≤ ∑ a, h a ^ 2 → ∑ a, h a ^ 2 ≤ (D:ℝ)*(q:ℝ)^2 →
      ∃ b s, ∃ J : Finset (Fin m), m ≤ 32*J.card ∧ ∀ j ∈ J,
        (δ*n ≤ ∑ i, (V b h j i / W s)^2) ∧ ((∑ i, (V b h j i / W s)^2) ≤ C))
    (hlab : ∀ b, Nonempty (LocalLabels (scaledBox q (V b) W)
      √((1-δ)*n) √((1-δ/2)*n) √(n:ℝ) (√(n:ℝ)+3*√C) L F B ℓ)) :
    ∃ g : (Fin D → Fin q) → PairPalette S T m L F B ℓ p t a b d k, AvoidsNested g := by
  exact nested_records hnp hqD (block hp ht hd hk (hnp ▸ hnle : p*t ≤ 2^k) hs)
    V W hk hD _hn hδ hle hZ hV hmix hlab

end
end TruthMines.Results.ProgressionColors
