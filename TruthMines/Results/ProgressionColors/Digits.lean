/-
Adapted from Danil Pokulevskii, E160Upper/Digits.lean (Apache-2.0).
Source revision and changes are documented in NOTICE.md.
-/
module

public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Four-term digit transfer for the thin-shell upper bound

We only need arithmetic progressions of length four. In this case the
Davis–Codex boundary labels can be replaced by two dyadic logarithms mod 3,
the factorial by parity, and a coarse interval label. At each digit these
take only 288 possible values. The proof handles both orientations of a
carry and all four triples, including the two with a gap.
-/

@[expose] public section

namespace TruthMines.Results.ProgressionColors
open Finset

/-- All the remaining colouring has to do on the integer box. -/
def AvoidsNested {D q : ℕ} {β : Type} (g : (Fin D → Fin q) → β) : Prop :=
  ∀ (x y z w : Fin D → Fin q) (h : Fin D → ℝ),
    1 ≤ ∑ i, (h i)^2 → (∑ i, (h i)^2) ≤ (D:ℝ)*(q:ℝ)^2 →
    (∀ i, ((y i).val:ℝ) = (x i).val + h i) →
    (∀ i, ((z i).val:ℝ) = (y i).val + h i) →
    (∀ i, ((w i).val:ℝ) = (z i).val + h i) →
    g x = g w → g y = g z → False

namespace Digits

variable {q D a b c d k : ℕ}

abbrev Tag := Fin 16 × Fin 2 × Fin 3 × Fin 3

def stamp (q a : ℕ) : Tag :=
  (⟨16*a/q % 16, Nat.mod_lt _ (by decide)⟩, ⟨a%2, Nat.mod_lt _ (by decide)⟩,
    ⟨Nat.log 2 (a+1) % 3, Nat.mod_lt _ (by decide)⟩,
    ⟨Nat.log 2 (q-a) % 3, Nat.mod_lt _ (by decide)⟩)

private lemma coarse {q a b : ℕ} (ha : a < q) (hb : b < q) (e : stamp q a = stamp q b) :
    16*a < 16*b+q ∧ 16*b < 16*a+q := by
  have hq : 0 < q := by omega
  have hx : 16*a/q < 16 := (Nat.div_lt_iff_lt_mul hq).2 (by omega)
  have hy : 16*b/q < 16 := (Nat.div_lt_iff_lt_mul hq).2 (by omega)
  have he : 16*a/q % 16 = 16*b/q % 16 := congrArg (fun z : Tag => z.1.val) e
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at he
  have ha' := Nat.mod_add_div (16*a) q
  have hb' := Nat.mod_add_div (16*b) q
  rw [he] at ha'
  have := Nat.mod_lt (16*a) hq
  have := Nat.mod_lt (16*b) hq
  omega

private lemma dyadic {x y : ℕ} (hx : 0 < x) (hlo : 2*x ≤ y) (hhi : y ≤ 3*x) :
    Nat.log 2 x % 3 ≠ Nat.log 2 y % 3 := by
  have l := Nat.log_monotone (b:=2) (show x * 2 ≤ y by omega)
  have u := Nat.log_monotone (b:=2) (show y ≤ x * 2 * 2 by omega)
  rw [Nat.log_mul_base (by decide) (by omega)] at l
  rw [Nat.log_mul_base (by decide) (by omega), Nat.log_mul_base (by decide) (by omega)] at u
  omega

/-- The first of the two consecutive pairs cannot cross the base boundary
between positions two and three. The two positive boundary distances are
`q-b` and `c+1`. -/
private lemma nowrap {q a b c d : ℕ} (hb : b < q)
    (hab : stamp q a = stamp q b) (hcd : stamp q c = stamp q d)
    (h : a+d = b+c) (hw : a+c+q = 2*b) : False := by
  rcases le_total (c+1) (q-b) with hR|hB
  · have eq : Nat.log 2 (q-a) % 3 = Nat.log 2 (q-b) % 3 :=
      congrArg (fun z : Tag => z.2.2.2.val) hab
    exact dyadic (x:=q-b) (y:=q-a) (by omega) (by omega) (by omega) eq.symm
  · have eq : Nat.log 2 (c+1) % 3 = Nat.log 2 (d+1) % 3 :=
      congrArg (fun z : Tag => z.2.2.1.val) hcd
    exact dyadic (x:=c+1) (y:=d+1) (by omega) (by omega) (by omega) eq

private lemma multiple {q x : ℤ} (hq : 0 < q) (hd : q ∣ x)
    (hl : -(2*q) < x) (hu : x < 2*q) : x = 0 ∨ x = q ∨ x = -q := by
  obtain ⟨z,rfl⟩ := hd
  have hz : -2 < z ∧ z < 2 := by
    constructor
    · apply (mul_lt_mul_iff_right₀ hq).mp
      linarith
    · apply (mul_lt_mul_iff_right₀ hq).mp
      linarith
  rcases show z = 0 ∨ z = 1 ∨ z = -1 by omega with rfl|rfl|rfl <;> simp

/-- Vanishes for the 3 positions (0,1,k+1). -/
def edge (k a b c : ℕ) : ℤ := (k:ℤ)*a + c - ((k:ℤ)+1)*b

private lemma edge_split (q k a b c : ℕ) :
    edge k a b c =
      edge k (a%q) (b%q) (c%q) + (q:ℤ)*edge k (a/q) (b/q) (c/q) := by
  have h (x : ℕ) : ((x%q:ℕ):ℤ) = x - (q:ℤ)*(x/q:ℕ) := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast Nat.mod_add_div x q
  unfold edge
  rw [h a, h b, h c]
  ring

private lemma edge_mod (q : ℕ) (h : edge k a b c = 0) :
    (q:ℤ) ∣ edge k (a%q) (b%q) (c%q) := by
  refine ⟨-edge k (a/q) (b/q) (c/q), ?_⟩
  rw [edge_split q] at h
  rw [mul_neg]
  exact eq_neg_of_add_eq_zero_left h

private lemma edge_next (hq : 0 < q) (h : edge k a b c = 0)
    (h' : edge k (a%q) (b%q) (c%q) = 0) : edge k (a/q) (b/q) (c/q) = 0 := by
  rw [edge_split q, h', zero_add] at h
  exact (mul_eq_zero.mp h).resolve_left (by omega)

private lemma triple (hk : k = 1 ∨ k = 2) (ha : a < q) (hb : b < q) (hc : c < q)
    (hab : stamp q a = stamp q b) (hbc : stamp q b = stamp q c)
    (h₁ : (q:ℤ) ∣ edge k a b c) : edge k a b c = 0 := by
  have := coarse ha hb hab
  have := coarse hb hc hbc
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h₁
  rcases hk with rfl|rfl <;> norm_num [edge] <;> omega

private lemma disjoint (hq : Odd q) (ha : a < q) (hb : b < q) (hc : c < q) (hd : d < q)
    (hp : (stamp q a = stamp q b ∧ stamp q c = stamp q d) ∨
      (stamp q a = stamp q c ∧ stamp q b = stamp q d) ∨
      (stamp q a = stamp q d ∧ stamp q b = stamp q c))
    (h₁ : (q:ℤ) ∣ edge 1 a b c) (h₂ : (q:ℤ) ∣ edge 1 b c d) :
    edge 1 a b c = 0 ∧ edge 1 b c d = 0 := by
  norm_num [edge] at h₁ h₂ ⊢
  have l := multiple (by omega) h₁ (by omega) (by omega)
  have r := multiple (by omega) h₂ (by omega) (by omega)
  rcases hp with ⟨e,f⟩|⟨e,f⟩|⟨e,f⟩
  · have := coarse ha hb e
    have := coarse hc hd f
    have st := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (Int.dvd_add h₁ h₂) (by omega)
    have h : a+d=b+c := by omega
    have hn : a+c+q ≠ 2*b := nowrap hb e f h
    have hr : d+b+q ≠ 2*c := nowrap hc f.symm e.symm (by omega)
    omega
  · have : a%2=c%2 := congrArg (fun t : Tag => t.2.1.val) e
    have : b%2=d%2 := congrArg (fun t : Tag => t.2.1.val) f
    obtain ⟨u,hu⟩ := hq
    omega
  · have := coarse ha hd e
    have := coarse hb hc f
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (Int.dvd_sub h₁ h₂) (by omega)
    omega

def vec (D : ℕ) (hq : Odd q) (a : ℕ) (i : Fin D) : Fin q :=
  ⟨a / q^i.val % q, Nat.mod_lt _ hq.pos⟩

private lemma vec_inj {hq : Odd q} (ha : a < q^D) (hb : b < q^D)
    (h : vec D hq a = vec D hq b) : a = b := by
  have hd : a / q^D = b / q^D := by rw [Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb]
  have h₀ : a / q^0 = b / q^0 := by
    refine Nat.decreasingInduction (motive := fun m _ => a / q^m = b / q^m) ?_ hd (Nat.zero_le D)
    intro i hi hnext
    rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hnext
    have hl : a/q^i % q = b/q^i % q := congrArg Fin.val (congrFun h ⟨i,hi⟩)
    calc
      _ = a/q^i % q + q*(a/q^i/q) := (Nat.mod_add_div _ _).symm
      _ = b/q^i % q + q*(b/q^i/q) := by rw [hl,hnext]
      _ = _ := Nat.mod_add_div _ _
  simpa using h₀

private lemma lift_triple {hq : Odd q} (hk : k = 1 ∨ k = 2)
    (h : edge k a b c = 0)
    (g : ∀ i : Fin D, stamp q (vec D hq a i).val = stamp q (vec D hq b i).val)
    (f : ∀ i : Fin D, stamp q (vec D hq b i).val = stamp q (vec D hq c i).val) :
    ∀ i, edge k (vec D hq a i).val (vec D hq b i).val (vec D hq c i).val = 0 := by
  have low (i : ℕ) (hi : i < D) (e : edge k (a/q^i) (b/q^i) (c/q^i) = 0) :
      edge k (a/q^i%q) (b/q^i%q) (c/q^i%q) = 0 :=
    triple hk (Nat.mod_lt _ hq.pos) (Nat.mod_lt _ hq.pos) (Nat.mod_lt _ hq.pos)
      (g ⟨i,hi⟩) (f ⟨i,hi⟩) (edge_mod q e)
  intro i
  apply low i.val i.isLt
  suffices ∀ j ≤ D, edge k (a/q^j) (b/q^j) (c/q^j) = 0 from this i i.isLt.le
  intro j hj
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    exact edge_next hq.pos (ih (by omega)) (low j hj (ih (by omega)))

private lemma lift_pairs {hq : Odd q}
    (h : edge 1 a b c = 0) (h' : edge 1 b c d = 0)
    (p : ∀ i : Fin D, let t := fun z => stamp q (vec D hq z i).val
                      (t a = t b ∧ t c = t d) ∨ (t a = t c ∧ t b = t d) ∨
                      (t a = t d ∧ t b = t c)) :
    ∀ i : Fin D, let z := fun a => (vec D hq a i).val
                 edge 1 (z a) (z b) (z c) = 0 ∧ edge 1 (z b) (z c) (z d) = 0 := by
  let P (i : ℕ) :=
    edge 1 (a/q^i) (b/q^i) (c/q^i) = 0 ∧ edge 1 (b/q^i) (c/q^i) (d/q^i) = 0
  have low (i : ℕ) (hi : i < D) (e : P i) :
      edge 1 (a/q^i%q) (b/q^i%q) (c/q^i%q) = 0 ∧
      edge 1 (b/q^i%q) (c/q^i%q) (d/q^i%q) = 0 :=
    disjoint hq (Nat.mod_lt _ hq.pos) (Nat.mod_lt _ hq.pos) (Nat.mod_lt _ hq.pos)
      (Nat.mod_lt _ hq.pos) (p ⟨i,hi⟩) (edge_mod q e.1) (edge_mod q e.2)
  intro i
  apply low i.val i.isLt
  suffices ∀ j ≤ D, P j from this i i.isLt.le
  intro j hj
  induction j with
  | zero => simpa [P] using And.intro h h'
  | succ j ih =>
    have e := ih (by omega)
    have l := low j hj e
    unfold P
    simp only [pow_succ, ← Nat.div_div_eq_div_mul]
    exact ⟨edge_next hq.pos e.1 l.1, edge_next hq.pos e.2 l.2⟩

def norm (x : Fin D → Fin q) : ℕ := ∑ i, (x i).val ^ 2

def label (x : Fin D → Fin q) : (Fin D → Tag) × Fin (D*q^2+1) :=
  (fun i => stamp q (x i).val, ⟨norm x, Nat.lt_succ_of_le (by
    unfold norm
    have h := Finset.sum_le_card_nsmul Finset.univ (fun i => (x i).val ^ 2) (q^2)
      (fun i _ => Nat.pow_le_pow_left (x i).isLt.le 2)
    simpa using h)⟩)

private lemma same_norm {x y : Fin D → Fin q} (h : label x = label y) : norm x = norm y :=
  congrArg (fun z => z.2.val) h

private lemma same_stamp {x y : Fin D → Fin q} (h : label x = label y) (i : Fin D) :
    stamp q (x i).val = stamp q (y i).val :=
  congrArg (fun z => z.1 i) h

private lemma norm_cast (x : Fin D → Fin q) :
    (norm x:ℝ) = ∑ i, ((x i).val : ℝ)^2 := by simp [norm]

private lemma dist_bounds {x y : Fin D → Fin q} (hne : x ≠ y) :
    1 ≤ ∑ i, (((y i).val:ℝ) - (x i).val)^2 ∧
    (∑ i, (((y i).val:ℝ) - (x i).val)^2) ≤ (D:ℝ)*(q:ℝ)^2 := by
  constructor
  · have : ∃ i, (x i).val ≠ (y i).val := by
      by_contra! h
      exact hne (funext fun i => Fin.ext (h i))
    obtain ⟨j,hj⟩ := this
    have lb : 1 ≤ (((y j).val:ℝ) - (x j).val)^2 := by
      rcases lt_or_gt_of_ne hj with l|r
      · have : ((x j).val:ℝ) + 1 ≤ (y j).val := by exact_mod_cast l
        nlinarith
      · have : ((y j).val:ℝ) + 1 ≤ (x j).val := by exact_mod_cast r
        nlinarith
    exact lb.trans (single_le_sum (f:=fun i => (((y i).val:ℝ) - (x i).val)^2)
      (fun _ _ => sq_nonneg _) (mem_univ j))
  · calc
      _ ≤ ∑ _ : Fin D, (q:ℝ)^2 := by
        apply sum_le_sum
        intro i _
        have hx := (Nat.cast_lt (α:=ℝ)).2 (x i).isLt
        have hy := (Nat.cast_lt (α:=ℝ)).2 (y i).isLt
        have ha : 0 ≤ (q:ℝ) - ((y i).val - ((x i).val:ℝ)) := by
          linarith [Nat.cast_nonneg (α:=ℝ) (x i).val]
        have hb : 0 ≤ (q:ℝ) + ((y i).val - ((x i).val:ℝ)) := by
          linarith [Nat.cast_nonneg (α:=ℝ) (y i).val]
        nlinarith [mul_nonneg ha hb]
      _ = _ := by simp

private lemma edge_real (h : edge k a b c = 0) :
    (c:ℝ) = (b:ℝ) + (k:ℝ) * ((b:ℝ) - a) := by
  unfold edge at h
  have h' : (k:ℝ)*a + c - ((k:ℝ)+1)*b = 0 := by exact_mod_cast h
  linarith

private lemma no_triple {hq : Odd q} (ha : a < q^D) (hb : b < q^D)
    (hne : a ≠ b) (hk : k = 1 ∨ k = 2) (h : edge k a b c = 0)
    (e : label (vec D hq a) = label (vec D hq b))
    (f : label (vec D hq b) = label (vec D hq c)) : False := by
  let x := vec D hq a
  let y := vec D hq b
  let z := vec D hq c
  have ne : x ≠ y := fun L => hne (vec_inj ha hb L)
  have he := lift_triple hk h (same_stamp e) (same_stamp f)
  have id : (k:ℝ)*(norm x:ℝ) + norm z = ((k:ℝ)+1) * (norm y:ℝ) +
      (k:ℝ)*(k+1) * ∑ i, (((y i).val:ℝ) - (x i).val)^2 := by
    rw [norm_cast, norm_cast, norm_cast, mul_sum, mul_sum, mul_sum, ← sum_add_distrib,
      ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have hi : ((z i).val:ℝ) = (y i).val + (k:ℝ)*(((y i).val:ℝ) - (x i).val) :=
      edge_real (he i)
    rw [hi]
    ring
  have l : norm x = norm y := same_norm e
  have r : norm y = norm z := same_norm f
  rw [l, ← r] at id
  have ht := (dist_bounds ne).1
  rcases hk with rfl|rfl <;> norm_num at id <;> linarith

variable {β : Type}

abbrev Palette (D q : ℕ) (β : Type) := ((Fin D → Tag) × Fin (D*q^2+1)) × β

def pack (hq : Odd q) (g : (Fin D → Fin q) → β) (a : ℕ) : Palette D q β :=
  (label (vec D hq a), g (vec D hq a))

def PairPattern {α : Type} (x y z w : α) : Prop :=
  (x = y ∧ z = w) ∨ (x = z ∧ y = w) ∨ (x = w ∧ y = z)

private lemma no_pairs {hq : Odd q} {g : (Fin D → Fin q) → β}
    (hg : AvoidsNested g) (ha : a < q^D) (hb : b < q^D) (hne : a ≠ b)
    (h : edge 1 a b c = 0) (h' : edge 1 b c d = 0)
    (hp : PairPattern (pack hq g a) (pack hq g b) (pack hq g c) (pack hq g d)) : False := by
  let x := vec D hq a
  let y := vec D hq b
  let z := vec D hq c
  let w := vec D hq d
  let s := fun i => ((y i).val:ℝ) - (x i).val
  have ne : x ≠ y := fun L => hne (vec_inj ha hb L)
  have he := @lift_pairs q D a b c d hq h h' (fun i => by
    rcases hp with ⟨e,f⟩|⟨e,f⟩|⟨e,f⟩
    · exact Or.inl ⟨same_stamp (congrArg Prod.fst e) i,same_stamp (congrArg Prod.fst f) i⟩
    · exact Or.inr (Or.inl ⟨same_stamp (congrArg Prod.fst e) i,same_stamp (congrArg Prod.fst f) i⟩)
    · exact Or.inr (Or.inr ⟨same_stamp (congrArg Prod.fst e) i,same_stamp (congrArg Prod.fst f) i⟩))
  have hy : ∀ i, ((y i).val:ℝ) = (x i).val + s i := by intro i; simp [s]
  have hz : ∀ i, ((z i).val:ℝ) = (y i).val + s i := by
    intro i
    simpa [s] using edge_real (he i).1
  have hw : ∀ i, ((w i).val:ℝ) = (z i).val + s i := by
    intro i
    have e : ((w i).val:ℝ) = (z i).val + (((z i).val:ℝ) - (y i).val) := by
      simpa using edge_real (he i).2
    linarith [hz i]
  obtain ⟨lo,hi⟩ := dist_bounds ne
  have id : (norm x:ℝ) + norm w = (norm y:ℝ) + norm z + 4*∑ i, (s i)^2 := by
    rw [norm_cast, norm_cast, norm_cast, norm_cast, mul_sum, ← sum_add_distrib,
      ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [hw, hz, hy]
    ring
  change 1 ≤ ∑ i, (s i)^2 at lo
  rcases hp with ⟨e,f⟩|⟨e,f⟩|⟨e,f⟩
  · have l : norm x = norm y := same_norm (congrArg Prod.fst e)
    have r : norm z = norm w := same_norm (congrArg Prod.fst f)
    rw [l,r] at id
    linarith
  · have l : norm x = norm z := same_norm (congrArg Prod.fst e)
    have r : norm y = norm w := same_norm (congrArg Prod.fst f)
    rw [l,r] at id
    linarith
  · exact hg x y z w s lo hi hy hz hw (congrArg Prod.snd e) (congrArg Prod.snd f)

private lemma three_colours {α : Type} [DecidableEq α] (x y z w : α)
    (h₁ : x = y → y = z → False)
    (h₂ : x = y → y = w → False)
    (h₃ : w = z → z = x → False)
    (h₄ : y = z → z = w → False)
    (hp : PairPattern x y z w → False) :
    3 ≤ ({x,y,z,w} : Finset α).card := by
  let S : Finset α := {x,y,z,w}
  have any (a b c : α) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
      (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) : 3 ≤ S.card := by
    have h : ({a,b,c} : Finset α) ⊆ S := by
      intro t ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl|rfl|rfl <;> assumption
    have hcard : ({a,b,c} : Finset α).card = 3 := by simp [ab,bc,ac]
    exact hcard.ge.trans (card_le_card h)
  by_cases xy : x = y
  · have yz : y ≠ z := h₁ xy
    have yw : y ≠ w := h₂ xy
    have zw : z ≠ w := fun e => hp (Or.inl ⟨xy,e⟩)
    exact any y z w (by simp [S]) (by simp [S]) (by simp [S]) yz zw yw
  by_cases xz : x = z
  · have yw : y ≠ w := fun e => hp (Or.inr (Or.inl ⟨xz,e⟩))
    have xw : x ≠ w := fun e => h₃ (e.symm.trans xz) xz.symm
    exact any x y w (by simp [S]) (by simp [S]) (by simp [S]) xy yw xw
  by_cases yz : y = z
  · have xw : x ≠ w := fun e => hp (Or.inr (Or.inr ⟨e,yz⟩))
    exact any x z w (by simp [S]) (by simp [S]) (by simp [S]) xz (h₄ yz) xw
  exact any x y z (by simp [S]) (by simp [S]) (by simp [S]) xy yz xz

private theorem packed {hq : Odd q} {g : (Fin D → Fin q) → β} (hg : AvoidsNested g)
    {α : Type} [DecidableEq α] (e : Palette D q β ≃ α)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < q^D)
    (h₁ : a+c = 2*b) (h₂ : b+d = 2*c) :
    3 ≤ ({e (pack hq g a),e (pack hq g b),e (pack hq g c),e (pack hq g d)} : Finset α).card := by
  have eq {v u : ℕ} (h : e (pack hq g v) = e (pack hq g u)) :
      label (vec D hq v) = label (vec D hq u) := congrArg Prod.fst (e.injective h)
  have ha : a < q^D := by omega
  have hb : b < q^D := by omega
  have hc : c < q^D := by omega
  have hx : edge 1 a b c = 0 := by norm_num [edge]; omega
  have hy : edge 1 b c d = 0 := by norm_num [edge]; omega
  have hu : edge 2 a b d = 0 := by norm_num [edge]; omega
  have hv : edge 2 d c a = 0 := by norm_num [edge]; omega
  refine three_colours _ _ _ _ ?_ ?_ ?_ ?_ ?_
  · exact fun l r => no_triple ha hb hab.ne (Or.inl rfl) hx (eq l) (eq r)
  · exact fun l r => no_triple ha hb hab.ne (Or.inr rfl) hu (eq l) (eq r)
  · exact fun l r => no_triple hd hc hcd.ne' (Or.inr rfl) hv (eq l) (eq r)
  · exact fun l r => no_triple hb hc hbc.ne (Or.inl rfl) hy (eq l) (eq r)
  · intro hp
    apply no_pairs (hq:=hq) hg ha hb hab.ne hx hy
    simpa only [PairPattern, Equiv.apply_eq_iff_eq] using hp

end Digits

open Digits in
/-- A colouring of the digit box that prevents the two nested equal pairs
extends to a colouring of [1,q^D] with at least three colours on every 4-AP. -/
theorem digitColoring {D q : ℕ} {β : Type} [Fintype β]
    (g : (Fin D → Fin q) → β) (hgood : AvoidsNested g) (hq : Odd q) :
    ∃ f : ℕ → Fin (288^D * (D*q^2+1) * Fintype.card β), ∀ a d : ℕ,
      1 ≤ a → 0 < d → a + 3*d ≤ q^D →
      3 ≤ ({f a, f (a+d), f (a+2*d), f (a+3*d)} : Finset _).card := by
  classical
  have hcard : Fintype.card (Digits.Palette D q β) = 288^D * (D*q^2+1) * Fintype.card β := by
    norm_num [Digits.Palette, Tag, Fintype.card_prod, Fintype.card_fun]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨fun x => e (pack hq g (x-1)), ?_⟩
  intro a d ha hd h
  exact packed hgood e (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

end TruthMines.Results.ProgressionColors
