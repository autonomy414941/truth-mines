/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.CommonLocalGasMatching
public import TruthMines.Core.MeasureTheory.GaugeTheory.Lattice4DWilson
import Mathlib.Tactic

/-! # The short connected-cluster lift from a periodic quotient to Z^4

A connected family of actual finite lattice supports is lifted by
successively attaching an overlapping template. Its total coordinate
diameter is bounded by the sum of the template diameters, independently
of the number of repeated occurrences. In particular diameter-zero
singleton occurrences incur no cost. -/

@[expose] public noncomputable section
open Finset Set
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.Probability.StatMech
namespace TruthMines.Results.YangMills4DMassGap.CommonLocalGas

abbrev UniversalSite := Fin 4 → ℤ

def projectSite (L : Fin 4 → ℕ) (z : UniversalSite) : Site4D L :=
  fun i => (z i : ZMod (L i))

@[simp] theorem projectSite_add (L : Fin 4 → ℕ) (a b : UniversalSite) :
    projectSite L (a+b)=projectSite L a+projectSite L b := by
  funext i; simp [projectSite]
@[simp] theorem projectSite_sub (L : Fin 4 → ℕ) (a b : UniversalSite) :
    projectSite L (a-b)=projectSite L a-projectSite L b := by
  funext i; simp [projectSite]
@[simp] theorem projectSite_neg (L : Fin 4 → ℕ) (a : UniversalSite) :
    projectSite L (-a)=-projectSite L a := by
  funext i; simp [projectSite]
@[simp] theorem projectSite_zero (L : Fin 4 → ℕ) : projectSite L 0=0 := by
  funext i; simp [projectSite]

def WithinDiameter (a b:UniversalSite) (d:ℕ):Prop :=
  ∀ i,(a i-b i).natAbs≤d

theorem WithinDiameter.mono {a b:UniversalSite}{d e:ℕ}
    (h:WithinDiameter a b d)(hde:d≤e):WithinDiameter a b e :=
  fun i=>(h i).trans hde

theorem WithinDiameter.symm {a b:UniversalSite}{d:ℕ}
    (h:WithinDiameter a b d):WithinDiameter b a d:=by
  intro i
  rw [show b i-a i=-(a i-b i) by ring,Int.natAbs_neg]
  exact h i

theorem WithinDiameter.triangle {a b c:UniversalSite}{d e:ℕ}
    (h:WithinDiameter a b d)(h':WithinDiameter b c e):WithinDiameter a c (d+e):=by
  intro i
  rw [show a i-c i=(a i-b i)+(b i-c i) by ring]
  exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (h i) (h' i))

theorem WithinDiameter.translate {a b:UniversalSite}{d:ℕ}
    (h:WithinDiameter a b d)(c:UniversalSite):WithinDiameter (c+a) (c+b) d:=by
  intro i
  change (c i+a i-(c i+b i)).natAbs≤d
  rw [show c i+a i-(c i+b i)=a i-b i by ring]
  exact h i

theorem projectSite_injective_near (L:Fin 4→ℕ){d:ℕ}(hL:∀ i,d<L i)
    {a b:UniversalSite}(h:WithinDiameter a b d)(he:projectSite L a=projectSite L b):
    a=b:=by
  funext i
  have hi := (ZMod.intCast_eq_intCast_iff_dvd_sub (a i) (b i) (L i)).mp (congrFun he i)
  obtain ⟨k,hk⟩:=hi
  by_cases hk0:k=0
  · rw [hk0,mul_zero] at hk;omega
  · have hab:(b i-a i).natAbs≤d:=h.symm i
    have hmul:=congrArg Int.natAbs hk
    rw [Int.natAbs_mul,Int.natAbs_natCast] at hmul
    have hlow : L i≤(L i)*k.natAbs:=by
      simpa using Nat.mul_le_mul_left (L i) (Int.natAbs_pos.mpr hk0)
    rw [←hmul] at hlow
    exact False.elim ((not_le_of_gt (hL i)) (hlow.trans hab))

variable {V:Type*}[Fintype V][DecidableEq V]

omit [Fintype V] in
private theorem adjacent_outside_of_connected
    (G:SimpleGraph V)(hG:G.Connected)(S:Finset V)(r:V)(hr:r∈S)
    {j:V}(hj:j∉S):∃ i∈S,∃ k∉S,G.Adj i k:=by
  by_contra! h
  have hrj := (G.reachable_iff_reflTransGen r j).mp (hG.preconnected r j)
  have hclosed : ∀ l, Relation.ReflTransGen G.Adj r l → l∈S := by
    intro l hl
    induction hl with
    | refl => exact hr
    | tail hab hbc ih =>
      by_contra hc
      exact h _ ih _ hc hbc
  exact hj (hclosed j hrj)

def liftedTemplate (T:V→Finset UniversalSite)(a:V→UniversalSite)(i:V) :
    Finset UniversalSite := (T i).image (fun z=>a i+z)

/-- Connected quotient polymer families with total template diameter
strictly below the shortest period admit a genuine rooted short lift.
The hypothesis of connectivity is in the actual overlap graph;
the only use of a spanning tree in the proof is adding a neighboring
vertex to the already lifted set. -/
theorem exists_rooted_short_lift (L:Fin 4→ℕ) (G:SimpleGraph V) (hG:G.Connected)
    (T:V→Finset UniversalSite)(D:V→ℕ)(b:V→Site4D L)(root:Site4D L)
    (r:V)(y:UniversalSite)(_hy:y∈T r)(hroot:b r+projectSite L y=root)
    (hD:∀ i a,a∈T i→∀ c∈T i,WithinDiameter a c (D i))
    (hAdj:∀ i j,G.Adj i j→∃ u∈T i,∃ v∈T j,
      b i+projectSite L u=b j+projectSite L v):
    ∃ a:V→UniversalSite,
      (∀ i,root+projectSite L (a i)=b i) ∧ a r+y=0 ∧
      ∀ i u,u∈T i→∀ j v,v∈T j→WithinDiameter (a i+u) (a j+v) (∑ k:V,D k):=by
  classical
  let Good (S:Finset V):Prop := r∈S ∧ ∃ a:V→UniversalSite,
    (∀ i∈S,root+projectSite L (a i)=b i) ∧ a r+y=0 ∧
    ∀ i∈S,∀ u∈T i,∀ j∈S,∀ v∈T j,
      WithinDiameter (a i+u) (a j+v) (∑ k∈S,D k)
  have hstart:Good {r} := by
    refine ⟨by simp,fun _=>-y,?_ ,by simp,?_⟩
    · intro i hi
      have hi':i=r:=by simpa using hi
      subst i
      simp only [projectSite_neg]
      rw [←hroot];abel
    · intro i hi u hu j hj v hv
      have hi':i=r:=by simpa using hi
      have hj':j=r:=by simpa using hj
      subst i j
      simpa using (hD r u hu v hv).translate (-y)
  let Sset:Finset (Finset V):=univ.filter Good
  have hnon:Sset.Nonempty:=⟨{r},by simp [Sset,hstart]⟩
  obtain ⟨S,hS,hmax⟩:=Finset.exists_max_image Sset Finset.card hnon
  have hf:Good S:= (mem_filter.mp hS).2
  obtain ⟨hr,a,ha,har,hdis⟩:=hf
  have hSall:S=Finset.univ:=by
    by_contra hne
    obtain ⟨j,hj⟩:∃ j:V,j∉S:=by
      by_contra! h;exact hne (eq_univ_of_forall h)
    obtain ⟨i,hi,k,hk,hik⟩:=adjacent_outside_of_connected G hG S r hr hj
    obtain ⟨u,hu,v,hv,hEq⟩:=hAdj i k hik
    let anew:=Function.update a k (a i+u-v)
    have hok:Good (insert k S):=by
      refine ⟨mem_insert_of_mem hr,anew,?_ ,?_ ,?_⟩
      · intro j hj
        rcases mem_insert.mp hj with hjk|hj'
        · subst j
          unfold anew
          rw [Function.update_self,projectSite_sub,projectSite_add]
          calc
            _=root+projectSite L (a i)+projectSite L u-projectSite L v:=by abel
            _=b i+projectSite L u-projectSite L v:=by rw [ha i hi]
            _=b k:=by rw [hEq];abel
        · have hne:j≠k:=fun H=>hk (H ▸ hj')
          rw [show anew j=a j from Function.update_of_ne hne _ _]
          exact ha j hj'
      · have hne:r≠k:=fun H=>hk (H ▸ hr)
        rw [show anew r=a r from Function.update_of_ne hne _ _];exact har
      · intro j hj s hs l hl t ht
        rw [sum_insert hk]
        have hnew:anew k+v=a i+u:=by simp [anew]
        have hold (j:V)(hj:j∈S):anew j=a j:=
          Function.update_of_ne (fun (H:j=k)=>hk (H ▸ hj)) _ _
        rcases mem_insert.mp hj with hjk|hj'
        · subst j
          rcases mem_insert.mp hl with hlk|hl'
          · subst l
            exact (hD k s hs t ht).translate (anew k) |>.mono (Nat.le_add_right _ _)
          · rw [hold l hl']
            have H:WithinDiameter (anew k+s) (a i+u) (D k):=by
              rw [←hnew];exact (hD k s hs v hv).translate _
            exact H.triangle (hdis i hi u hu l hl' t ht)
        · rw [hold j hj']
          rcases mem_insert.mp hl with hlk|hl'
          · subst l
            have H:WithinDiameter (anew k+t) (a i+u) (D k):=by
              rw [←hnew];exact (hD k t ht v hv).translate _
            exact (H.triangle (hdis i hi u hu j hj' s hs)).symm
          · rw [hold l hl']
            exact (hdis j hj' s hs l hl' t ht).mono (Nat.le_add_left _ _)
    have hmem:insert k S∈Sset:=by simp [Sset,hok]
    have hcontra:=hmax _ hmem
    rw [card_insert_of_notMem hk] at hcontra
    omega
  subst S
  exact ⟨a,fun i=>ha i (mem_univ _),har,fun i u hu j v hv=>hdis i (mem_univ _) u hu j (mem_univ _) v hv⟩

end TruthMines.Results.YangMills4DMassGap.CommonLocalGas
end
