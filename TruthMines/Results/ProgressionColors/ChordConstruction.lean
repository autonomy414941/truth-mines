module

public import TruthMines.Results.ProgressionColors.ChordRecords
public import TruthMines.Results.ProgressionColors.Construction

/-! # Eliminating a step on a listed block without a norm header -/

@[expose] public noncomputable section

namespace TruthMines.Results.ProgressionColors.Chord
open Finset

variable {j t k m n D q p a b : ℕ}

abbrev Long (j p t n a k : ℕ) := Fin (6*k+1) → InnerTag j p t n a
abbrev Short (t n b k : ℕ) := Fin (6*k+1) → OuterTag t n b

theorem records (hj : 1 ≤ j) (ht : t = 4^j) (hp : 0 < p) (hn : n = p*t)
    (hk : 1 ≤ k) (hle : n ≤ 2^k) (hs : Selector.Scores n a b (M t:ℝ)⁻¹) :
    BlockRecords p t k (Long j p t n a k) (Short t n b k) := by
  obtain ⟨I,O,hIO⟩ := one_scale hj ht hp hn hs
  let e : Fin n ≃ (Fin p × Fin t) := (Fintype.equivFinOfCardEq (by simp [hn])).symm
  let view (v : Vec p t) (i : Fin (6*k+1)) (l : Fin n) := rescale v i.val (e l)
  refine ⟨fun v i => I (view v i),fun v i => O (view v i),
    fun x y z w g hx hy _ h1 h2 h3 hI hO => ?_⟩
  by_contra! hne
  obtain ⟨hl,hu⟩ := step_bounds x y g hx hy h1 hne
  have ht0 : 0 < t := by rw [ht]; positivity
  obtain ⟨i,hi,hi'⟩ := active_scale g hp ht0 hk (by rwa [←hn]) hl hu
  have hmass : ∑ l, view g i l ^ 2 = mass (rescale g i.val) :=
    Equiv.sum_comp e (fun l => rescale g i.val l ^ 2)
  have he : (n:ℝ) = (p:ℝ)*t := by rw [hn,Nat.cast_mul]
  have hlin (v w : Vec p t) (hw : ∀ l, w l = v l+g l) (l) :
      view w i l = view v i l + view g i l := by
    unfold view rescale; rw [hw]; ring
  exact hIO _ _ _ _ (view g i) (by rwa [hmass,he]) (by rwa [hmass,he])
    (hlin _ _ h1) (hlin _ _ h2) (hlin _ _ h3) (congrFun hI i) (congrFun hO i)

abbrev Palette (j k m n p t a b : ℕ) :=
  ShellPalette j k m (Long j p t n a k) (Short t n b k)

structure Params (j t k m n D q p a b : ℕ) : Prop where
  hj : 1 ≤ j
  ht : t = 4^j
  hk : k = t^8
  hm : m = t^7
  hn : n = 10^8*k^2
  hD : D = m*n
  hq : q = 1+6*4^k
  hp : p = 10^8*t^15
  ha : a = 32*(16*t^3)*(10^4*t^12)
  hb : b = 32*(16*t^3)*(10^6*j*t^4)

theorem Params.shell (h : Params j t k m n D q p a b) : Shell j t k m n D q p := by
  have ht : 0 < t := by rw [h.ht]; positivity
  exact ⟨h.hj,h.ht,h.hm.ge,by rw [h.hm,h.hk]; gcongr; decide,
    by rw [h.hk]; gcongr; decide,h.hn,h.hD,h.hq,by rw [h.hn,h.hp,h.hk]; ring⟩

theorem Params.coloring (h : Params j t k m n D q p a b) :
    ∃ g : (Fin D → Fin q) → Palette j k m n p t a b, AvoidsNested g := by
  obtain ⟨ht,_,_,_,hk,_,hnp,hnD,_,_,hd,hd'⟩ := h.shell.basic
  have hp : 0 < p := by rw [h.hp]; positivity
  have hs : Selector.Scores n a b (M t:ℝ)⁻¹ := by
    rw [h.ha,h.hb,h.hn,h.hk,←pow_mul]
    simpa only [M,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
      Selector.power_lists (r:=12) (v:=4) (d:=3) h.hj h.ht (by decide) (by decide) (by decide)
  exact h.shell.coloring (records h.hj h.ht hp hnp (by omega) (hnD.trans (hd.trans hd')) hs)

end TruthMines.Results.ProgressionColors.Chord
