import FormalConjectures.ErdosProblems.«827»
import Mathlib

-- ===== reductions/Erdos827.erdos_827.variants.n_five_le.R1.lean =====

/-
# Erdős 827: five points with distinct circumradii

Martínez and Roldán-Pensado, “Points defining triangles with distinct
circumradii” (2015), Theorem 1.2, state the bound 37. The counting argument
in §3 of arXiv:1402.6276 counts pairs of equal-radius triangles sharing one
vertex. A pair can also share an edge; its union then leaves the fifth
point undetermined.

The first step records the fixed-chord geometry. The second is a finite
color-counting statement addressing both kinds of overlap. The remaining
geometric case is a point incident with thirteen distinct triangles of a
single circumradius. -/
namespace OMA.R_Erdos827_erdos_827_variants_n_five_le_R1
open Finset EuclideanGeometry Erdos827
open scoped Classical

/-- Triangle circumradii are well defined; at most two third vertices
complete a fixed chord to a triangle of any specified radius. -/
def H1 : Prop := ∀ X : Finset ℝ², InGeneralPosition (X:Set ℝ²) →
  ∃ c : Finset ℝ²→ℝ,
    (∀ T⊆X,T.card=3 → ∀ r, c T=r ↔ OnCircleOfRadius T r) ∧
    ∀ B⊆X,B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2

/-- A triple coloring with at most two completions per fixed pair and at most
twelve equal-colored triangles at any one vertex has five rainbow vertices. -/
def H2 : Prop := ∀ (X : Finset ℝ²) (c : Finset ℝ²→ℝ), X.card=37 →
  (∀ B⊆X,B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2) →
  (∀ a∈X,∀ r,(((X.erase a).powersetCard 2).filter (fun B => c (insert a B)=r)).card≤12) →
  ∃ Y⊆X, Y.card=5 ∧ Set.InjOn c (Y.powersetCard 3 : Set (Finset ℝ²))

/-- The geometric dense case: thirteen triangles of the same radius have a
common vertex. A rainbow five-set may use any of the 37 vertices. -/
def H3 : Prop := ∀ (X : Finset ℝ²), X.card=37 → InGeneralPosition (X:Set ℝ²) →
  ∀ a∈X,∀ r,13≤(((X.erase a).powersetCard 2).filter
    (fun B => OnCircleOfRadius (insert a B) r)).card →
  ∃ Y⊆X,Y.card=5 ∧ HasDistinctCircumradii Y

theorem main : H1 → H2 → H3 → type_of% @Erdos827.erdos_827.variants.n_five_le := by
  intro geometry rainbow dense
  show sInf _ ≤ 37
  apply Nat.sInf_le
  intro X size general
  obtain ⟨c,track,cap⟩ := geometry X general
  by_cases thin : ∀ a∈X,∀ r,
      (((X.erase a).powersetCard 2).filter (fun B => c (insert a B)=r)).card≤12
  · obtain ⟨Y,yx,sy,injective⟩ := rainbow X c size cap thin
    refine ⟨Y,yx,sy,?_⟩
    intro T ty U uy st su ne r hr hs
    apply ne
    exact injective (mem_powersetCard.mpr ⟨ty,st⟩) (mem_powersetCard.mpr ⟨uy,su⟩)
      (((track T (Subset.trans ty yx) st r).mpr hr).trans
        ((track U (Subset.trans uy yx) su r).mpr hs).symm)
  · push Not at thin
    obtain ⟨a,ax,r,many⟩ := thin
    apply dense X size general a ax r
    apply many.trans_le (card_le_card ?_)
    intro B hb
    obtain ⟨be,eq⟩ := mem_filter.mp hb
    obtain ⟨sub,sb⟩ := mem_powersetCard.mp be
    have bx : insert a B⊆X := insert_subset ax (Subset.trans sub (erase_subset ..))
    have ab : a∉B := fun mem => notMem_erase a X (sub mem)
    exact mem_filter.mpr ⟨be,(track _ bx (by rw [card_insert_of_notMem ab,sb]) r).mp eq⟩

end OMA.R_Erdos827_erdos_827_variants_n_five_le_R1


-- ===== proofs/Erdos827.erdos_827.variants.n_five_le.R1.H1.lean =====

-- Step Erdos827.erdos_827.variants.n_five_le.R1.H1: hypothesis H1 of reduction
-- Erdos827.erdos_827.variants.n_five_le.R1
-- Credit: @ivillar
--
-- REUSE. The lemmas two_distances, radius_unique_at_insert, three_insert_impossible and
-- radius_unique below are taken unchanged from the merged proof
-- proofs/Erdos827.erdos_827.variants.martinez_roldan_pensado.lean by @Genbox (PR #1550).

/-
Three non-collinear points are affinely independent, so they lie on a circle
(`AffineIndependent.existsUnique_dist_eq`); its radius is unique (`radius_unique`), so the chosen
radius `c T` satisfies `c T = r ↔ OnCircleOfRadius T r`. With no four points concyclic, at most two
third points complete a fixed chord to a triangle of a given radius (`three_insert_impossible`).
-/

open Erdos827 EuclideanGeometry Finset

namespace OMA.Erdos827FiveH1

private theorem two_distances {a b c d e : ℝ²} {r s : ℝ}
    (hab : a ≠ b) (hcd : c ≠ d)
    (ha : dist c a = r) (hb : dist d a = r) (he : dist e a = r)
    (ha' : dist c b = s) (hb' : dist d b = s) (he' : dist e b = s) :
    e = c ∨ e = d :=
  eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hab hcd ha hb he ha' hb' he'

private theorem radius_unique_at_insert {E : Finset ℝ²} (hE : E.card = 2)
    {x : ℝ²} (hx : x ∉ E) {r s : ℝ}
    (h₁ : OnCircleOfRadius (insert x E) r) (h₂ : OnCircleOfRadius (insert x E) s) :
    r = s := by
  classical
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hE
  obtain ⟨c, hc⟩ := h₁
  obtain ⟨d, hd⟩ := h₂
  have hax : a ∈ (insert x {a, b} : Finset ℝ²) := by simp
  have hbx : b ∈ (insert x {a, b} : Finset ℝ²) := by simp
  have hxx : x ∈ (insert x {a, b} : Finset ℝ²) := by simp
  by_cases he : c = d
  · exact (hc x hxx).symm.trans (he ▸ hd x hxx)
  · exact False.elim (hx (by
      rcases two_distances he hab (hc a hax) (hc b hbx) (hc x hxx)
        (hd a hax) (hd b hbx) (hd x hxx) with h | h <;> simp [h]))

private theorem three_insert_impossible {X E : Finset ℝ²}
    (hX : NoFourConcyclic (X : Set ℝ²)) (hEX : E ⊆ X) (hE : E.card = 2)
    {x y z : ℝ²} (hxX : x ∈ X) (hyX : y ∈ X) (hzX : z ∈ X)
    (hx : x ∉ E) (hy : y ∉ E) (hz : z ∉ E)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {r : ℝ}
    (h₁ : OnCircleOfRadius (insert x E) r) (h₂ : OnCircleOfRadius (insert y E) r)
    (h₃ : OnCircleOfRadius (insert z E) r) : False := by
  classical
  have centers_ne {u v c : ℝ²} (huX : u ∈ X) (hvX : v ∈ X)
      (hu : u ∉ E) (hv : v ∉ E) (huv : u ≠ v)
      (huc : ∀ w ∈ insert u E, dist w c = r)
      (hvc : ∀ w ∈ insert v E, dist w c = r) : False := by
    apply hX (↑(insert u (insert v E)) : Set ℝ²)
    · intro w hw
      obtain rfl | hw := Finset.mem_insert.mp (Finset.mem_coe.mp hw)
      · exact huX
      · obtain rfl | hw := Finset.mem_insert.mp hw
        · exact hvX
        · exact hEX hw
    · rw [Set.ncard_coe_finset, Finset.card_insert_of_notMem (by simp [huv, hu]),
        Finset.card_insert_of_notMem hv, hE]
    · refine ⟨c, r, ?_⟩
      intro w hw
      obtain rfl | hw := Finset.mem_insert.mp (Finset.mem_coe.mp hw)
      · exact huc _ (Finset.mem_insert_self ..)
      · exact hvc w hw
  obtain ⟨c, hc⟩ := h₁
  obtain ⟨d, hd⟩ := h₂
  obtain ⟨e, he⟩ := h₃
  have hcd : c ≠ d := fun hh => centers_ne hxX hyX hx hy hxy hc (hh ▸ hd)
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hE
  have ha (w : ℝ²) : a ∈ (insert w {a, b} : Finset ℝ²) := by simp
  have hb (w : ℝ²) : b ∈ (insert w {a, b} : Finset ℝ²) := by simp
  obtain h | h := two_distances hab hcd
    ((dist_comm _ _).trans (hc a (ha x))) ((dist_comm _ _).trans (hd a (ha y)))
    ((dist_comm _ _).trans (he a (ha z))) ((dist_comm _ _).trans (hc b (hb x)))
    ((dist_comm _ _).trans (hd b (hb y))) ((dist_comm _ _).trans (he b (hb z)))
  · exact centers_ne hxX hzX hx hz hxz hc (h ▸ he)
  · exact centers_ne hyX hzX hy hz hyz hd (h ▸ he)

private theorem radius_unique {T : Finset ℝ²} (hT : T.card = 3) {r s : ℝ}
    (hr : OnCircleOfRadius T r) (hs : OnCircleOfRadius T s) : r = s := by
  classical
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  have hE : (T.erase p).card = 2 := by
    have := Finset.card_erase_add_one hp
    omega
  exact radius_unique_at_insert hE (notMem_erase p T)
    (by simpa [insert_erase hp] using hr) (by simpa [insert_erase hp] using hs)

private theorem exists_radius {X : Finset ℝ²} (hX : NonTrilinear (X : Set ℝ²)) {T : Finset ℝ²}
    (hT : T ⊆ X) (h3 : T.card = 3) : ∃ r, OnCircleOfRadius T r := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp h3
  have hcol : ¬ Collinear ℝ ({a, b, c} : Set ℝ²) :=
    hX (hT (by simp)) (hT (by simp)) (hT (by simp)) hab hbc hac
  have hind : AffineIndependent ℝ ![a, b, c] := affineIndependent_iff_not_collinear_set.mpr hcol
  obtain ⟨cs, ⟨_, hcs⟩, _⟩ := hind.existsUnique_dist_eq
  refine ⟨cs.radius, cs.center, fun p hp => ?_⟩
  have hp' : p ∈ Set.range ![a, b, c] := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  exact EuclideanGeometry.mem_sphere.mp (hcs hp')

end OMA.Erdos827FiveH1

open Erdos827 EuclideanGeometry Finset OMA.Erdos827FiveH1 in
theorem OMA.Leaf_R1_H1 : OMA.R_Erdos827_erdos_827_variants_n_five_le_R1.H1 := by
  unfold OMA.R_Erdos827_erdos_827_variants_n_five_le_R1.H1
  intro X hX
  obtain ⟨hNT, hNF⟩ := hX
  classical
  let c : Finset ℝ² → ℝ := fun T => if h : ∃ r, OnCircleOfRadius T r then h.choose else 0
  have hc : ∀ T ⊆ X, T.card = 3 → OnCircleOfRadius T (c T) := by
    intro T hT h3
    have h := exists_radius hNT hT h3
    simp only [c, dif_pos h]
    exact h.choose_spec
  refine ⟨c, ?_, ?_⟩
  · intro T hT h3 r
    constructor
    · rintro rfl
      exact hc T hT h3
    · intro hr
      exact radius_unique h3 (hc T hT h3) hr
  · intro B hB h2 r
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.mp hlt
    rw [Finset.mem_filter, Finset.mem_sdiff] at hx hy hz
    have hins (w : ℝ²) (hw : w ∈ X) (hwB : w ∉ B) :
        OnCircleOfRadius (insert w B) (c (insert w B)) :=
      hc _ (Finset.insert_subset hw hB) (by rw [Finset.card_insert_of_notMem hwB, h2])
    have ox := hins x hx.1.1 hx.1.2
    have oy := hins y hy.1.1 hy.1.2
    have oz := hins z hz.1.1 hz.1.2
    rw [hx.2] at ox
    rw [hy.2] at oy
    rw [hz.2] at oz
    exact three_insert_impossible hNF hB h2 hx.1.1 hy.1.1 hz.1.1 hx.1.2 hy.1.2 hz.1.2
      hxy hxz hyz ox oy oz


-- ===== proofs/Erdos827.erdos_827.variants.n_five_le.R1.H2.lean =====

/- A second count corrects the overlap among five-sets containing bad four-sets.
If there are d bad four-sets, at most 25*d+46620 five-sets contain one.
The remaining bad five-sets and twice the bad four-sets use at most 128205
vertex-link collisions. The pair-link bound gives d ≤ 11322, leaving at least
666 rainbow five-sets among the 435897 five-sets. -/

namespace OMA.RainbowFive
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α]

lemma exchange {β γ : Type*} (S : Finset β) (T : Finset γ) (R : β → γ → Prop) [∀ a b, Decidable (R a b)] :
    (∑ a ∈ S, (T.filter (R a)).card) = ∑ b ∈ T, (S.filter fun a => R a b).card := by
  simp only [card_filter]
  exact sum_comm

lemma restrict_below (X d : Finset α) (sub : d⊆X) (k : ℕ) :
    ((X.powersetCard k).filter (· ⊆ d)) = d.powersetCard k := by
  ext z
  simp only [mem_filter,mem_powersetCard]
  exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨h.1.trans sub,h.2⟩,h.1⟩⟩

lemma choose_sum {β γ : Type*} (S : Finset β) (D : Finset γ) (R : β → γ → Prop) [∀ a b, Decidable (R a b)] :
    (∑ a ∈ S, ((D.filter (R a)).card).choose 2) =
    ∑ Q ∈ D.powersetCard 2, (S.filter fun a => ∀ d ∈ Q, R a d).card := by
  have one (a : β) : (D.filter (R a)).powersetCard 2 =
      (D.powersetCard 2).filter (fun Q => ∀ d ∈ Q, R a d) := by
    ext Q
    simp only [mem_filter,mem_powersetCard]
    constructor
    · intro h
      exact ⟨⟨h.1.trans (filter_subset _ _),h.2⟩,fun d hd => (mem_filter.mp (h.1 hd)).2⟩
    · rintro ⟨⟨sub,sz⟩,rel⟩
      exact ⟨fun d hd => mem_filter.mpr ⟨sub hd,rel d hd⟩,sz⟩
  calc _ = ∑ a ∈ S, ((D.powersetCard 2).filter (fun Q => ∀ d ∈ Q, R a d)).card :=
         sum_congr rfl fun a _ => (card_powersetCard 2 (D.filter (R a))).symm.trans (congrArg Finset.card (one a))
       _ = _ := exchange _ _ _

lemma pair_shadow (X : Finset α) (D : Finset (Finset α)) (hd : D ⊆ X.powersetCard 4) :
    (∑ B ∈ X.powersetCard 3, ((D.filter (B ⊆ ·)).card).choose 2) ≤
    ∑ Y ∈ X.powersetCard 5, ((D.filter (· ⊆ Y)).card).choose 2 := by
  rw [choose_sum (X.powersetCard 3) D (fun B d => B⊆d),
      choose_sum (X.powersetCard 5) D (fun Y d => d⊆Y)]
  apply sum_le_sum
  intro Q hQ
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hQ
  obtain ⟨d,e,ne,rfl⟩ := card_eq_two.mp sz
  have ds := mem_powersetCard.mp (hd (sub (by simp : d ∈ ({d,e} : Finset _))))
  have es := mem_powersetCard.mp (hd (sub (by simp : e ∈ ({d,e} : Finset _))))
  have hlt : (d∩e).card < 4 := by
    by_contra! h
    have one := eq_of_subset_of_card_le (inter_subset_left (s₁ := d) (s₂ := e)) (ds.2 ▸ h)
    have two := eq_of_subset_of_card_le (inter_subset_right (s₁ := d) (s₂ := e)) (es.2 ▸ h)
    exact ne (one.symm.trans two)
  by_cases haveB : ∃ B ∈ X.powersetCard 3, B⊆d ∧ B⊆e
  · obtain ⟨B,hB,hBd,hBe⟩ := haveB
    have z := card_le_card (subset_inter hBd hBe)
    have sb := (mem_powersetCard.mp hB).2
    have hi : (d∩e).card=3 := by omega
    have un := card_union_add_card_inter d e
    have hu : d∪e ∈ X.powersetCard 5 :=
      mem_powersetCard.mpr ⟨union_subset ds.1 es.1,by omega⟩
    have small : ((X.powersetCard 3).filter (fun a => ∀ b ∈ ({d,e}:Finset _), a⊆b)).card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha b hb
      have ident (z) (hz : z ∈ (X.powersetCard 3).filter (fun a => ∀ b ∈ ({d,e}:Finset _), a⊆b)) :
          z=d∩e := by
        obtain ⟨hz,holds⟩ := mem_filter.mp hz
        apply eq_of_subset_of_card_le (subset_inter (holds d (by simp)) (holds e (by simp)))
        rw [hi,(mem_powersetCard.mp hz).2]
      exact (ident a ha).trans (ident b hb).symm
    apply small.trans
    apply card_pos.mpr
    exact ⟨d∪e,mem_filter.mpr ⟨hu,by simp⟩⟩
  · have no : ((X.powersetCard 3).filter (fun a => ∀ b ∈ ({d,e}:Finset _), a⊆b)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨ha,ok⟩ := mem_filter.mp ha
      exact haveB ⟨a,ha,ok d (by simp),ok e (by simp)⟩
    rw [no,card_empty]
    exact Nat.zero_le _

lemma shadow_budget (X : Finset α) (D : Finset (Finset α)) (hX : X.card=37)
    (hd : D ⊆ X.powersetCard 4) :
    ((X.powersetCard 5).filter fun Y => ∃ d ∈ D, d⊆Y).card ≤ 25*D.card + 46620 := by
  let A := X.powersetCard 3
  let Z := X.powersetCard 5
  let n (B : Finset α) := (D.filter (B ⊆ ·)).card
  let k (Y : Finset α) := (D.filter (· ⊆ Y)).card
  have na : (∑ B ∈ A, n B) = 4*D.card := by
    change (∑ B ∈ A, (D.filter (B⊆·)).card) = _
    rw [exchange A D (fun B d => B⊆d)]
    have one (d) (h : d∈D) : (A.filter (·⊆d)).card=4 := by
      obtain ⟨s,sz⟩ := mem_powersetCard.mp (hd h)
      dsimp only [A]
      rw [restrict_below _ _ s,card_powersetCard,sz]; decide
    simpa [mul_comm] using sum_congr rfl one
  have kz : (∑ Y ∈ Z, k Y) = 33*D.card := by
    change (∑ Y ∈ Z, (D.filter (·⊆Y)).card) = _
    rw [exchange Z D (fun Y d => d⊆Y)]
    have one (d) (h : d∈D) : (Z.filter (d⊆·)).card=33 := by
      obtain ⟨s,sz⟩ := mem_powersetCard.mp (hd h)
      dsimp only [Z]
      rw [card_filter_powersetCard_subset _ _ _ s (by omega),sz,hX]; decide
    simpa [mul_comm] using sum_congr rfl one
  have choose_low (a : ℕ) : 5*a ≤ a.choose 2 + 15 := by
    induction a with
    | zero => decide
    | succ a ih =>
      by_cases h : a<5
      · interval_cases a <;> decide
      · have iden : (a+1).choose 2 = a + a.choose 2 := by simpa only [Nat.choose_one_right] using Nat.choose_succ_succ a 1
        omega
  have countA : A.card=7770 := by dsimp only [A]; rw [card_powersetCard,hX]; decide
  have lo := sum_le_sum (s := A) (fun B _ => choose_low (n B))
  simp only [←mul_sum,sum_add_distrib,sum_const,smul_eq_mul,countA,na] at lo
  have common := pair_shadow X D hd
  change (∑ B ∈ A, (n B).choose 2) ≤ ∑ Y ∈ Z, (k Y).choose 2 at common
  have upper (Y) (hY : Y∈Z) : 2*(k Y).choose 2 + 5*(if 0<k Y then 1 else 0) ≤ 5*k Y := by
    have h : D.filter (·⊆Y) ⊆ Y.powersetCard 4 := fun d h => mem_powersetCard.mpr
      ⟨(mem_filter.mp h).2,(mem_powersetCard.mp (hd (mem_filter.mp h).1)).2⟩
    have bound := card_le_card h
    rw [card_powersetCard,(mem_powersetCard.mp hY).2] at bound
    change k Y ≤ 5 at bound
    generalize e : k Y = a at *
    interval_cases a <;> decide
  have up := sum_le_sum upper
  simp only [sum_add_distrib,←mul_sum,kz] at up
  have c : ((X.powersetCard 5).filter fun Y => ∃ d ∈ D,d⊆Y).card =
      ∑ Y ∈ Z, if 0<k Y then 1 else 0 := by
    rw [card_filter]
    apply sum_congr rfl
    intro Y _
    have iff : (∃ d ∈ D,d⊆Y) ↔ 0<k Y := by simp only [k,card_pos,filter_nonempty_iff]
    simp only [iff]
  rw [c]
  omega

end OMA.RainbowFive


namespace OMA.RainbowFive
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α]

lemma link_budget (S : Finset (Finset α)) (c : Finset α → ℝ) (F : Finset (Finset α))
    (p q : Finset α → Finset α) (k : ℕ)
    (pair : ∀ Y∈F, p Y∈S ∧ q Y∈S ∧ p Y ≠ q Y ∧ c (p Y)=c (q Y) ∧ p Y ∪ q Y=Y)
    (cap : ∀ r, (S.filter fun T => c T=r).card ≤ k+1) : 2*F.card ≤ S.card*k := by
  classical
  let R (Y T : Finset α) := T=p Y ∨ T=q Y
  have low (Y) (h : Y∈F) : 2 ≤ (S.filter (R Y)).card := by
    obtain ⟨hp,hq,ne,_,_⟩ := pair Y h
    have eq : S.filter (R Y)={p Y,q Y} := by ext T; simp [R]; aesop
    simp [eq,ne]
  have high (T) (hT : T ∈ S) : (F.filter (fun Y => R Y T)).card ≤ k := by
    let other (Y : Finset α) := if T=p Y then q Y else p Y
    have info {Y} (h : Y ∈ F.filter (fun Y => R Y T)) :
        other Y ∈ S ∧ other Y ≠ T ∧ c (other Y) = c T ∧ T ∪ other Y=Y := by
      obtain ⟨hY,rel⟩ := mem_filter.mp h
      obtain ⟨hp,hq,ne,col,un⟩ := pair Y hY
      rcases rel with e|e
      · simp only [other,e,ite_true]
        exact ⟨hq,ne.symm,col.symm,un⟩
      · simp only [other,e,if_neg ne.symm]
        exact ⟨hp,ne,col,(union_comm _ _).trans un⟩
    have cmp : (F.filter (fun Y => R Y T)).card ≤ ((S.filter fun U => c U=c T).erase T).card := by
      apply card_le_card_of_injOn other
      · intro Y h
        obtain ⟨hs,hn,hc,_⟩ := info h
        exact mem_erase.mpr ⟨hn,mem_filter.mpr ⟨hs,hc⟩⟩
      · intro Y hY Z hZ eq
        rw [←(info hY).2.2.2,←(info hZ).2.2.2,eq]
    have del := card_erase_add_one (mem_filter.mpr ⟨hT,rfl⟩ : T∈S.filter fun U => c U=c T)
    have lim := cap (c T)
    omega
  have e : F.card • (2:ℕ) ≤ S.card • k :=
    card_nsmul_le_card_nsmul (r := R) (s := F) (t := S) low high
  simpa only [smul_eq_mul,mul_comm F.card] using e

lemma vertex_fiber (X : Finset α) (c : Finset α → ℝ) (a : α) (r : ℝ)
    (cap : (((X.erase a).powersetCard 2).filter (fun B => c (insert a B)=r)).card ≤ 12) :
    (((X.powersetCard 3).filter ({a} ⊆ ·)).filter (fun T => c T=r)).card ≤ 12 := by
  apply le_trans _ cap
  apply card_le_card_of_injOn (fun T : Finset α => T.erase a)
  · intro T hT
    obtain ⟨hT,col⟩ := mem_filter.mp hT
    obtain ⟨hT,contains⟩ := mem_filter.mp hT
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hT
    have ha := singleton_subset_iff.mp contains
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨erase_subset_erase _ sub,?_⟩,?_⟩
    · rw [card_erase_of_mem ha,sz]
    · simpa only [insert_erase ha] using col
  · intro T hT U hU eq
    have h (V) (hv : V ∈ ((X.powersetCard 3).filter ({a} ⊆ ·)).filter (fun T => c T=r)) :
        a∈V := singleton_subset_iff.mp (mem_filter.mp (mem_filter.mp hv).1).2
    exact (insert_erase (h _ hT)).symm.trans ((congrArg (insert a) eq).trans (insert_erase (h _ hU)))

lemma edge_fiber (X B : Finset α) (c : Finset α → ℝ) (r : ℝ) (sb : B.card=2)
    (cap : ((X\B).filter fun z => c (insert z B)=r).card ≤ 2) :
    (((X.powersetCard 3).filter (B ⊆ ·)).filter (fun T => c T=r)).card ≤ 2 := by
  let S := ((X.powersetCard 3).filter (B ⊆ ·)).filter fun T => c T=r
  let Z := (X\B).filter fun z => c (insert z B)=r
  have sub : S ⊆ Z.image (fun z => insert z B) := by
    intro T h
    obtain ⟨hT,col⟩ := mem_filter.mp h
    obtain ⟨hT,contains⟩ := mem_filter.mp hT
    obtain ⟨tx,st⟩ := mem_powersetCard.mp hT
    have cs : (T\B).card=1 := by rw [card_sdiff_of_subset contains,st,sb]
    obtain ⟨z,hz⟩ := card_eq_one.mp cs
    have inD : z∈T\B := by rw [hz]; simp
    have eq : insert z B=T := by
      rw [←singleton_union,←hz,sdiff_union_of_subset contains]
    exact mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_sdiff.mpr
      ⟨tx (mem_sdiff.mp inD).1,(mem_sdiff.mp inD).2⟩,eq ▸ col⟩,eq⟩
  exact (card_le_card sub).trans (card_image_le.trans cap)

end OMA.RainbowFive


namespace OMA.RainbowFive
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α]

theorem rainbow_five (X : Finset α) (c : Finset α → ℝ) (hX : X.card=37)
    (edges : ∀ B⊆X, B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2)
    (vertices : ∀ a∈X,∀ r,(((X.erase a).powersetCard 2).filter (fun B => c (insert a B)=r)).card≤12) :
    ∃ Y⊆X, Y.card=5 ∧ Set.InjOn c (Y.powersetCard 3 : Set (Finset α)) := by
  classical
  by_contra! no
  let bad (Y : Finset α) := ¬ Set.InjOn c (Y.powersetCard 3 : Set (Finset α))
  let D := (X.powersetCard 4).filter bad
  let E := (X.powersetCard 5).filter fun Y => ¬ ∃ d∈D,d⊆Y
  let F := D∪E
  have fd : D ⊆ F := subset_union_left
  have fe : E ⊆ F := subset_union_right
  have dX : D ⊆ X.powersetCard 4 := filter_subset _ _
  have eX : E ⊆ X.powersetCard 5 := filter_subset _ _
  have points {Y : Finset α} (hY : Y ∈ F) : Y⊆X := by
    rcases mem_union.mp hY with h|h
    · exact (mem_powersetCard.mp (dX h)).1
    · exact (mem_powersetCard.mp (eX h)).1
  have de : Disjoint D E := disjoint_left.mpr fun Y hd he => by
    have four := (mem_powersetCard.mp (dX hd)).2
    have five := (mem_powersetCard.mp (eX he)).2
    omega
  have pick (Y : Finset α) (hY : Y∈F) :
      ∃ p q : Finset α, p ∈ X.powersetCard 3 ∧ q ∈ X.powersetCard 3 ∧
        p≠q ∧ c p=c q ∧ p∪q=Y := by
    have hb : bad Y := by
      rcases mem_union.mp hY with h|h
      · exact (mem_filter.mp h).2
      · exact no Y (points hY) (mem_powersetCard.mp (eX h)).2
    change ¬ Set.InjOn _ _ at hb
    simp only [Set.InjOn,not_forall] at hb
    push Not at hb
    obtain ⟨p,hp,q,hq,col,ne⟩ := hb
    obtain ⟨py,sp⟩ := mem_powersetCard.mp hp
    obtain ⟨qy,sq⟩ := mem_powersetCard.mp hq
    have un : p∪q ⊆ Y := union_subset py qy
    have more : 3 < (p∪q).card := by
      by_contra! le
      have ep := eq_of_subset_of_card_le (subset_union_left (s₂ := q)) (show (p∪q).card ≤ p.card by omega)
      have eq := eq_of_subset_of_card_le (subset_union_right (s₁ := p)) (show (p∪q).card ≤ q.card by omega)
      exact ne (ep.trans eq.symm)
    refine ⟨p,q,mem_powersetCard.mpr ⟨py.trans (points hY),sp⟩,
      mem_powersetCard.mpr ⟨qy.trans (points hY),sq⟩,ne,col,?_⟩
    apply eq_of_subset_of_card_le un
    rcases mem_union.mp hY with hd|he
    · rw [(mem_powersetCard.mp (dX hd)).2]; omega
    · have sz := (mem_powersetCard.mp (eX he)).2
      by_contra! lt
      have su : (p∪q).card=4 := by omega
      apply (mem_filter.mp he).2
      refine ⟨p∪q,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨un.trans (points hY),su⟩,?_⟩,un⟩
      intro injective
      exact ne (injective (mem_powersetCard.mpr ⟨subset_union_left,sp⟩)
        (mem_powersetCard.mpr ⟨subset_union_right,sq⟩) col)
  choose! p q pair using pick
  let I (Y : Finset α) := p Y ∩ q Y
  have iX (Y) (hy : Y∈F) : I Y ⊆ X :=
    inter_subset_left.trans (mem_powersetCard.mp (pair Y hy).1).1
  have ic (Y) (hy : Y∈F) : Y.card+(I Y).card=6 := by
    obtain ⟨hp,hq,_,_,un⟩ := pair Y hy
    simpa only [I,un,(mem_powersetCard.mp hp).2,(mem_powersetCard.mp hq).2] using card_union_add_card_inter (p Y) (q Y)
  let S (B : Finset α) := (X.powersetCard 3).filter (B⊆·)
  let L (B : Finset α) := F.filter fun Y => B⊆I Y
  have bound (B : Finset α) (k : ℕ) (lim : ∀ r, ((S B).filter fun T => c T=r).card ≤ k+1) :
      2*(L B).card ≤ (S B).card*k := by
    apply link_budget (S B) c (L B) p q k _ lim
    intro Y hy
    obtain ⟨yf,bi⟩ := mem_filter.mp hy
    obtain ⟨hp,hq,ne,col,un⟩ := pair Y yf
    exact ⟨mem_filter.mpr ⟨hp,bi.trans inter_subset_left⟩,mem_filter.mpr ⟨hq,bi.trans inter_subset_right⟩,ne,col,un⟩
  have degree (a : α) (ha : a∈X) : 2*((L {a}).card) ≤ 6930 := by
    have b := bound {a} 11 (fun r => vertex_fiber X c a r (vertices a ha r))
    have k : (S {a}).card=630 := by
      dsimp only [S]; rw [card_filter_powersetCard_subset _ _ _ (singleton_subset_iff.mpr ha) (by simp),hX,card_singleton]; decide
    omega
  have countV : (∑ a ∈ X, (L {a}).card)=2*D.card+E.card := by
    change (∑ a ∈ X, (F.filter (fun Y => {a}⊆I Y)).card)=_
    rw [exchange X F (fun a Y => {a}⊆I Y)]
    have each (Y) (hy : Y∈F) : (X.filter fun a => {a}⊆I Y).card = (I Y).card := by
      congr 1; ext a
      simp only [mem_filter,singleton_subset_iff]
      exact ⟨And.right,fun ha => ⟨iX Y hy ha,ha⟩⟩
    rw [sum_congr rfl each]
    change (∑ Y ∈ D∪E, (I Y).card)=_
    rw [sum_union de]
    have dcount (Y) (hy : Y∈D) : (I Y).card=2 := by
      have := ic Y (fd hy); have := (mem_powersetCard.mp (dX hy)).2; omega
    have ecount (Y) (hy : Y∈E) : (I Y).card=1 := by
      have := ic Y (fe hy); have := (mem_powersetCard.mp (eX hy)).2; omega
    rw [sum_congr rfl dcount,sum_congr rfl ecount]
    simp [mul_comm]
  have many := sum_le_sum degree
  simp only [←mul_sum,countV,sum_const,smul_eq_mul,hX] at many
  have per (B) (hB : B ∈ X.powersetCard 2) : (L B).card ≤ 17 := by
    obtain ⟨bx,sb⟩ := mem_powersetCard.mp hB
    have b := bound B 1 (fun r => edge_fiber X B c r sb (edges B bx sb r))
    have s : (S B).card=35 := by
      dsimp only [S]; rw [card_filter_powersetCard_subset _ _ _ bx (by omega),sb,hX]; decide
    omega
  have dBound : D.card ≤ 11322 := by
    have sub (Y) (h : Y∈D) : I Y ∈ X.powersetCard 2 := by
      refine mem_powersetCard.mpr ⟨iX Y (fd h),?_⟩
      have := ic Y (fd h); have := (mem_powersetCard.mp (dX h)).2; omega
    have inequality : D.card ≤ ∑ B ∈ X.powersetCard 2, (L B).card := by
      calc D.card = ∑ Y ∈ D, (1:ℕ) := by simp
           _ ≤ ∑ Y ∈ D, ((X.powersetCard 2).filter (·⊆I Y)).card := sum_le_sum (fun Y h =>
                  card_pos.mpr ⟨I Y,mem_filter.mpr ⟨sub Y h,Subset.rfl⟩⟩)
           _ ≤ _ := by
             rw [exchange D (X.powersetCard 2) (fun Y B => B ⊆ I Y)]
             exact sum_le_sum fun B _ => card_le_card (filter_subset_filter _ fd)
    have b := sum_le_sum per
    rw [sum_const,smul_eq_mul,card_powersetCard,hX] at b
    rw [show Nat.choose 37 2 = 666 by decide] at b
    omega
  have shadow := shadow_budget X D hX dX
  have parts := card_filter_add_card_filter_not (s := X.powersetCard 5) (fun Y => ∃ d∈D,d⊆Y)
  change _ + E.card = _ at parts
  rw [card_powersetCard,hX] at parts
  rw [show Nat.choose 37 5 = 435897 by decide] at parts
  omega
end OMA.RainbowFive


theorem OMA.Leaf_R1_H2 : OMA.R_Erdos827_erdos_827_variants_n_five_le_R1.H2 := by
  exact OMA.RainbowFive.rainbow_five


-- ===== reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.lean =====

-- Reduction Erdos827.erdos_827.variants.n_five_le.R1.H3.R3 of step Erdos827.erdos_827.variants.n_five_le.R1.H3
-- Credit: @bnb9001
-- Reused code: fixed-chord bound and radius coloring by @ivillar (#4882) and @Genbox (#1550);
-- shadow budget and link counting by Marcus Buffett (#4926) and @lettucrisp (#25886).

/- # Erdős 827, dense case: a refined count absorbs up to 26 dense pairs

The merged count (`n_five_le.R1.H2`, Marcus Buffett #4926; one dense pair in
`n_five_le.R1.H3.R2`, @lettucrisp #25886) charges every five-set whose two equal-radius
triangles meet in one vertex `a` to an equal-colour pair of edges of the radius link at `a`.
That link has maximum degree two. Two disjoint link edges joined by a third link edge never
give such a five-set, since the three triangles contain a bad four-set. For a graph of maximum
degree two, the adjacent pairs minus these distance-one pairs number at most half the edges,
plus the edges of triangle components. Triangle components are paid for by four-sets with
three equal faces, which carry at least six ordered equal-face pairs.

Set `d` = bad four-sets, `A` = ordered equal-colour pairs of triangles sharing an edge
(`A ≤ 666 * 34`, `A ≥ 2d + 4 d₃`), and `EX` = the dense excess below. Then the bad five-sets
without a bad four-set number at most `(279720 + EX - 4A + 16 d₃)/2`, while
`shadow_budget` leaves at least `389277 - 25d` of them. So `EX ≥ 23310` unless a rainbow
five-set exists. No geometry beyond the fixed-chord bound is used.

The surviving configurations are split by whether some vertex carries two distinct dense radii
(H1) or every vertex carries at most one (H2), in which case at least 27 vertices are dense.
The helper notions of the count (triangles through a vertex, edge-sharing partners, middle
edges, ordered edge-sharing pairs) are written out in full, since a reduction file declares no
definitions besides its hypotheses. -/


-- The radius coloring below is copied from the merged reduction n_five_le.R1.H3.R1
-- (fixed-chord bound by @ivillar, #4882, reusing @Genbox, #1550).
open Erdos827 EuclideanGeometry Finset

namespace OMA.Erdos827RefinedGeoAux

private theorem two_distances {a b c d e : ℝ²} {r s : ℝ}
    (hab : a ≠ b) (hcd : c ≠ d)
    (ha : dist c a = r) (hb : dist d a = r) (he : dist e a = r)
    (ha' : dist c b = s) (hb' : dist d b = s) (he' : dist e b = s) :
    e = c ∨ e = d :=
  eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hab hcd ha hb he ha' hb' he'

private theorem radius_unique_at_insert {E : Finset ℝ²} (hE : E.card = 2)
    {x : ℝ²} (hx : x ∉ E) {r s : ℝ}
    (h₁ : OnCircleOfRadius (insert x E) r) (h₂ : OnCircleOfRadius (insert x E) s) :
    r = s := by
  classical
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hE
  obtain ⟨c, hc⟩ := h₁
  obtain ⟨d, hd⟩ := h₂
  have hax : a ∈ (insert x {a, b} : Finset ℝ²) := by simp
  have hbx : b ∈ (insert x {a, b} : Finset ℝ²) := by simp
  have hxx : x ∈ (insert x {a, b} : Finset ℝ²) := by simp
  by_cases he : c = d
  · exact (hc x hxx).symm.trans (he ▸ hd x hxx)
  · exact False.elim (hx (by
      rcases two_distances he hab (hc a hax) (hc b hbx) (hc x hxx)
        (hd a hax) (hd b hbx) (hd x hxx) with h | h <;> simp [h]))

private theorem three_insert_impossible {X E : Finset ℝ²}
    (hX : NoFourConcyclic (X : Set ℝ²)) (hEX : E ⊆ X) (hE : E.card = 2)
    {x y z : ℝ²} (hxX : x ∈ X) (hyX : y ∈ X) (hzX : z ∈ X)
    (hx : x ∉ E) (hy : y ∉ E) (hz : z ∉ E)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {r : ℝ}
    (h₁ : OnCircleOfRadius (insert x E) r) (h₂ : OnCircleOfRadius (insert y E) r)
    (h₃ : OnCircleOfRadius (insert z E) r) : False := by
  classical
  have centers_ne {u v c : ℝ²} (huX : u ∈ X) (hvX : v ∈ X)
      (hu : u ∉ E) (hv : v ∉ E) (huv : u ≠ v)
      (huc : ∀ w ∈ insert u E, dist w c = r)
      (hvc : ∀ w ∈ insert v E, dist w c = r) : False := by
    apply hX (↑(insert u (insert v E)) : Set ℝ²)
    · intro w hw
      obtain rfl | hw := Finset.mem_insert.mp (Finset.mem_coe.mp hw)
      · exact huX
      · obtain rfl | hw := Finset.mem_insert.mp hw
        · exact hvX
        · exact hEX hw
    · rw [Set.ncard_coe_finset, Finset.card_insert_of_notMem (by simp [huv, hu]),
        Finset.card_insert_of_notMem hv, hE]
    · refine ⟨c, r, ?_⟩
      intro w hw
      obtain rfl | hw := Finset.mem_insert.mp (Finset.mem_coe.mp hw)
      · exact huc _ (Finset.mem_insert_self ..)
      · exact hvc w hw
  obtain ⟨c, hc⟩ := h₁
  obtain ⟨d, hd⟩ := h₂
  obtain ⟨e, he⟩ := h₃
  have hcd : c ≠ d := fun hh => centers_ne hxX hyX hx hy hxy hc (hh ▸ hd)
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hE
  have ha (w : ℝ²) : a ∈ (insert w {a, b} : Finset ℝ²) := by simp
  have hb (w : ℝ²) : b ∈ (insert w {a, b} : Finset ℝ²) := by simp
  obtain h | h := two_distances hab hcd
    ((dist_comm _ _).trans (hc a (ha x))) ((dist_comm _ _).trans (hd a (ha y)))
    ((dist_comm _ _).trans (he a (ha z))) ((dist_comm _ _).trans (hc b (hb x)))
    ((dist_comm _ _).trans (hd b (hb y))) ((dist_comm _ _).trans (he b (hb z)))
  · exact centers_ne hxX hzX hx hz hxz hc (h ▸ he)
  · exact centers_ne hyX hzX hy hz hyz hd (h ▸ he)

private theorem radius_unique {T : Finset ℝ²} (hT : T.card = 3) {r s : ℝ}
    (hr : OnCircleOfRadius T r) (hs : OnCircleOfRadius T s) : r = s := by
  classical
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  have hE : (T.erase p).card = 2 := by
    have := Finset.card_erase_add_one hp
    omega
  exact radius_unique_at_insert hE (notMem_erase p T)
    (by simpa [insert_erase hp] using hr) (by simpa [insert_erase hp] using hs)

private theorem exists_radius {X : Finset ℝ²} (hX : NonTrilinear (X : Set ℝ²)) {T : Finset ℝ²}
    (hT : T ⊆ X) (h3 : T.card = 3) : ∃ r, OnCircleOfRadius T r := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp h3
  have hcol : ¬ Collinear ℝ ({a, b, c} : Set ℝ²) :=
    hX (hT (by simp)) (hT (by simp)) (hT (by simp)) hab hbc hac
  have hind : AffineIndependent ℝ ![a, b, c] := affineIndependent_iff_not_collinear_set.mpr hcol
  obtain ⟨cs, ⟨_, hcs⟩, _⟩ := hind.existsUnique_dist_eq
  refine ⟨cs.radius, cs.center, fun p hp => ?_⟩
  have hp' : p ∈ Set.range ![a, b, c] := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  exact EuclideanGeometry.mem_sphere.mp (hcs hp')

end OMA.Erdos827RefinedGeoAux

open Erdos827 EuclideanGeometry Finset OMA.Erdos827RefinedGeoAux in
theorem Erdos827RefinedGeo.radius_coloring : ∀ X : Finset ℝ², InGeneralPosition (X:Set ℝ²) →
  ∃ c : Finset ℝ²→ℝ, (∀ T⊆X,T.card=3 → ∀ r, c T=r ↔ OnCircleOfRadius T r) ∧
    ∀ B⊆X,B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2 := by
  intro X hX
  obtain ⟨hNT, hNF⟩ := hX
  classical
  let c : Finset ℝ² → ℝ := fun T => if h : ∃ r, OnCircleOfRadius T r then h.choose else 0
  have hc : ∀ T ⊆ X, T.card = 3 → OnCircleOfRadius T (c T) := by
    intro T hT h3
    have h := exists_radius hNT hT h3
    simp only [c, dif_pos h]
    exact h.choose_spec
  refine ⟨c, ?_, ?_⟩
  · intro T hT h3 r
    constructor
    · rintro rfl
      exact hc T hT h3
    · intro hr
      exact radius_unique h3 (hc T hT h3) hr
  · intro B hB h2 r
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.mp hlt
    rw [Finset.mem_filter, Finset.mem_sdiff] at hx hy hz
    have hins (w : ℝ²) (hw : w ∈ X) (hwB : w ∉ B) :
        OnCircleOfRadius (insert w B) (c (insert w B)) :=
      hc _ (Finset.insert_subset hw hB) (by rw [Finset.card_insert_of_notMem hwB, h2])
    have ox := hins x hx.1.1 hx.1.2
    have oy := hins y hy.1.1 hy.1.2
    have oz := hins z hz.1.1 hz.1.2
    rw [hx.2] at ox
    rw [hy.2] at oy
    rw [hz.2] at oz
    exact three_insert_impossible hNF hB h2 hx.1.1 hy.1.1 hz.1.1 hx.1.2 hy.1.2 hz.1.2
      hxy hxz hyz ox oy oz



namespace OMA.DenseMany
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α]

lemma exchange {β γ : Type*} (S : Finset β) (T : Finset γ) (R : β → γ → Prop) [∀ a b, Decidable (R a b)] :
    (∑ a ∈ S, (T.filter (R a)).card) = ∑ b ∈ T, (S.filter fun a => R a b).card := by
  simp only [card_filter]
  exact sum_comm

lemma restrict_below (X d : Finset α) (sub : d⊆X) (k : ℕ) :
    ((X.powersetCard k).filter (· ⊆ d)) = d.powersetCard k := by
  ext z
  simp only [mem_filter,mem_powersetCard]
  exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨h.1.trans sub,h.2⟩,h.1⟩⟩

lemma choose_sum {β γ : Type*} (S : Finset β) (D : Finset γ) (R : β → γ → Prop) [∀ a b, Decidable (R a b)] :
    (∑ a ∈ S, ((D.filter (R a)).card).choose 2) =
    ∑ Q ∈ D.powersetCard 2, (S.filter fun a => ∀ d ∈ Q, R a d).card := by
  have one (a : β) : (D.filter (R a)).powersetCard 2 =
      (D.powersetCard 2).filter (fun Q => ∀ d ∈ Q, R a d) := by
    ext Q
    simp only [mem_filter,mem_powersetCard]
    constructor
    · intro h
      exact ⟨⟨h.1.trans (filter_subset _ _),h.2⟩,fun d hd => (mem_filter.mp (h.1 hd)).2⟩
    · rintro ⟨⟨sub,sz⟩,rel⟩
      exact ⟨fun d hd => mem_filter.mpr ⟨sub hd,rel d hd⟩,sz⟩
  calc _ = ∑ a ∈ S, ((D.powersetCard 2).filter (fun Q => ∀ d ∈ Q, R a d)).card :=
         sum_congr rfl fun a _ => (card_powersetCard 2 (D.filter (R a))).symm.trans (congrArg Finset.card (one a))
       _ = _ := exchange _ _ _

lemma pair_shadow (X : Finset α) (D : Finset (Finset α)) (hd : D ⊆ X.powersetCard 4) :
    (∑ B ∈ X.powersetCard 3, ((D.filter (B ⊆ ·)).card).choose 2) ≤
    ∑ Y ∈ X.powersetCard 5, ((D.filter (· ⊆ Y)).card).choose 2 := by
  rw [choose_sum (X.powersetCard 3) D (fun B d => B⊆d),
      choose_sum (X.powersetCard 5) D (fun Y d => d⊆Y)]
  apply sum_le_sum
  intro Q hQ
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hQ
  obtain ⟨d,e,ne,rfl⟩ := card_eq_two.mp sz
  have ds := mem_powersetCard.mp (hd (sub (by simp : d ∈ ({d,e} : Finset _))))
  have es := mem_powersetCard.mp (hd (sub (by simp : e ∈ ({d,e} : Finset _))))
  have hlt : (d∩e).card < 4 := by
    by_contra! h
    have one := eq_of_subset_of_card_le (inter_subset_left (s₁ := d) (s₂ := e)) (ds.2 ▸ h)
    have two := eq_of_subset_of_card_le (inter_subset_right (s₁ := d) (s₂ := e)) (es.2 ▸ h)
    exact ne (one.symm.trans two)
  by_cases haveB : ∃ B ∈ X.powersetCard 3, B⊆d ∧ B⊆e
  · obtain ⟨B,hB,hBd,hBe⟩ := haveB
    have z := card_le_card (subset_inter hBd hBe)
    have sb := (mem_powersetCard.mp hB).2
    have hi : (d∩e).card=3 := by omega
    have un := card_union_add_card_inter d e
    have hu : d∪e ∈ X.powersetCard 5 :=
      mem_powersetCard.mpr ⟨union_subset ds.1 es.1,by omega⟩
    have small : ((X.powersetCard 3).filter (fun a => ∀ b ∈ ({d,e}:Finset _), a⊆b)).card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha b hb
      have ident (z) (hz : z ∈ (X.powersetCard 3).filter (fun a => ∀ b ∈ ({d,e}:Finset _), a⊆b)) :
          z=d∩e := by
        obtain ⟨hz,holds⟩ := mem_filter.mp hz
        apply eq_of_subset_of_card_le (subset_inter (holds d (by simp)) (holds e (by simp)))
        rw [hi,(mem_powersetCard.mp hz).2]
      exact (ident a ha).trans (ident b hb).symm
    apply small.trans
    apply card_pos.mpr
    exact ⟨d∪e,mem_filter.mpr ⟨hu,by simp⟩⟩
  · have no : ((X.powersetCard 3).filter (fun a => ∀ b ∈ ({d,e}:Finset _), a⊆b)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨ha,ok⟩ := mem_filter.mp ha
      exact haveB ⟨a,ha,ok d (by simp),ok e (by simp)⟩
    rw [no,card_empty]
    exact Nat.zero_le _

lemma shadow_budget (X : Finset α) (D : Finset (Finset α)) (hX : X.card=37)
    (hd : D ⊆ X.powersetCard 4) :
    ((X.powersetCard 5).filter fun Y => ∃ d ∈ D, d⊆Y).card ≤ 25*D.card + 46620 := by
  let A := X.powersetCard 3
  let Z := X.powersetCard 5
  let n (B : Finset α) := (D.filter (B ⊆ ·)).card
  let k (Y : Finset α) := (D.filter (· ⊆ Y)).card
  have na : (∑ B ∈ A, n B) = 4*D.card := by
    change (∑ B ∈ A, (D.filter (B⊆·)).card) = _
    rw [exchange A D (fun B d => B⊆d)]
    have one (d) (h : d∈D) : (A.filter (·⊆d)).card=4 := by
      obtain ⟨s,sz⟩ := mem_powersetCard.mp (hd h)
      dsimp only [A]
      rw [restrict_below _ _ s,card_powersetCard,sz]; decide
    simpa [mul_comm] using sum_congr rfl one
  have kz : (∑ Y ∈ Z, k Y) = 33*D.card := by
    change (∑ Y ∈ Z, (D.filter (·⊆Y)).card) = _
    rw [exchange Z D (fun Y d => d⊆Y)]
    have one (d) (h : d∈D) : (Z.filter (d⊆·)).card=33 := by
      obtain ⟨s,sz⟩ := mem_powersetCard.mp (hd h)
      dsimp only [Z]
      rw [card_filter_powersetCard_subset _ _ _ s (by omega),sz,hX]; decide
    simpa [mul_comm] using sum_congr rfl one
  have choose_low (a : ℕ) : 5*a ≤ a.choose 2 + 15 := by
    induction a with
    | zero => decide
    | succ a ih =>
      by_cases h : a<5
      · interval_cases a <;> decide
      · have iden : (a+1).choose 2 = a + a.choose 2 := by simpa only [Nat.choose_one_right] using Nat.choose_succ_succ a 1
        omega
  have countA : A.card=7770 := by dsimp only [A]; rw [card_powersetCard,hX]; decide
  have lo := sum_le_sum (s := A) (fun B _ => choose_low (n B))
  simp only [←mul_sum,sum_add_distrib,sum_const,smul_eq_mul,countA,na] at lo
  have common := pair_shadow X D hd
  change (∑ B ∈ A, (n B).choose 2) ≤ ∑ Y ∈ Z, (k Y).choose 2 at common
  have upper (Y) (hY : Y∈Z) : 2*(k Y).choose 2 + 5*(if 0<k Y then 1 else 0) ≤ 5*k Y := by
    have h : D.filter (·⊆Y) ⊆ Y.powersetCard 4 := fun d h => mem_powersetCard.mpr
      ⟨(mem_filter.mp h).2,(mem_powersetCard.mp (hd (mem_filter.mp h).1)).2⟩
    have bound := card_le_card h
    rw [card_powersetCard,(mem_powersetCard.mp hY).2] at bound
    change k Y ≤ 5 at bound
    generalize e : k Y = a at *
    interval_cases a <;> decide
  have up := sum_le_sum upper
  simp only [sum_add_distrib,←mul_sum,kz] at up
  have c : ((X.powersetCard 5).filter fun Y => ∃ d ∈ D,d⊆Y).card =
      ∑ Y ∈ Z, if 0<k Y then 1 else 0 := by
    rw [card_filter]
    apply sum_congr rfl
    intro Y _
    have iff : (∃ d ∈ D,d⊆Y) ↔ 0<k Y := by simp only [k,card_pos,filter_nonempty_iff]
    simp only [iff]
  rw [c]
  omega

end OMA.DenseMany

namespace OMA.DenseMany
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α]

lemma link_budget (S : Finset (Finset α)) (c : Finset α → ℝ) (F : Finset (Finset α))
    (p q : Finset α → Finset α) (k : ℕ)
    (pair : ∀ Y∈F, p Y∈S ∧ q Y∈S ∧ p Y ≠ q Y ∧ c (p Y)=c (q Y) ∧ p Y ∪ q Y=Y)
    (cap : ∀ r, (S.filter fun T => c T=r).card ≤ k+1) : 2*F.card ≤ S.card*k := by
  classical
  let R (Y T : Finset α) := T=p Y ∨ T=q Y
  have low (Y) (h : Y∈F) : 2 ≤ (S.filter (R Y)).card := by
    obtain ⟨hp,hq,ne,_,_⟩ := pair Y h
    have eq : S.filter (R Y)={p Y,q Y} := by ext T; simp [R]; aesop
    simp [eq,ne]
  have high (T) (hT : T ∈ S) : (F.filter (fun Y => R Y T)).card ≤ k := by
    let other (Y : Finset α) := if T=p Y then q Y else p Y
    have info {Y} (h : Y ∈ F.filter (fun Y => R Y T)) :
        other Y ∈ S ∧ other Y ≠ T ∧ c (other Y) = c T ∧ T ∪ other Y=Y := by
      obtain ⟨hY,rel⟩ := mem_filter.mp h
      obtain ⟨hp,hq,ne,col,un⟩ := pair Y hY
      rcases rel with e|e
      · simp only [other,e,ite_true]
        exact ⟨hq,ne.symm,col.symm,un⟩
      · simp only [other,e,if_neg ne.symm]
        exact ⟨hp,ne,col,(union_comm _ _).trans un⟩
    have cmp : (F.filter (fun Y => R Y T)).card ≤ ((S.filter fun U => c U=c T).erase T).card := by
      apply card_le_card_of_injOn other
      · intro Y h
        obtain ⟨hs,hn,hc,_⟩ := info h
        exact mem_erase.mpr ⟨hn,mem_filter.mpr ⟨hs,hc⟩⟩
      · intro Y hY Z hZ eq
        rw [←(info hY).2.2.2,←(info hZ).2.2.2,eq]
    have del := card_erase_add_one (mem_filter.mpr ⟨hT,rfl⟩ : T∈S.filter fun U => c U=c T)
    have lim := cap (c T)
    omega
  have e : F.card • (2:ℕ) ≤ S.card • k :=
    card_nsmul_le_card_nsmul (r := R) (s := F) (t := S) low high
  simpa only [smul_eq_mul,mul_comm F.card] using e

lemma vertex_fiber (X : Finset α) (c : Finset α → ℝ) (a : α) (r : ℝ) (k : ℕ)
    (cap : (((X.erase a).powersetCard 2).filter (fun B => c (insert a B)=r)).card ≤ k) :
    (((X.powersetCard 3).filter ({a} ⊆ ·)).filter (fun T => c T=r)).card ≤ k := by
  apply le_trans _ cap
  apply card_le_card_of_injOn (fun T : Finset α => T.erase a)
  · intro T hT
    obtain ⟨hT,col⟩ := mem_filter.mp hT
    obtain ⟨hT,contains⟩ := mem_filter.mp hT
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hT
    have ha := singleton_subset_iff.mp contains
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨erase_subset_erase _ sub,?_⟩,?_⟩
    · rw [card_erase_of_mem ha,sz]
    · simpa only [insert_erase ha] using col
  · intro T hT U hU eq
    have h (V) (hv : V ∈ ((X.powersetCard 3).filter ({a} ⊆ ·)).filter (fun T => c T=r)) :
        a∈V := singleton_subset_iff.mp (mem_filter.mp (mem_filter.mp hv).1).2
    exact (insert_erase (h _ hT)).symm.trans ((congrArg (insert a) eq).trans (insert_erase (h _ hU)))

lemma edge_fiber (X B : Finset α) (c : Finset α → ℝ) (r : ℝ) (sb : B.card=2)
    (cap : ((X\B).filter fun z => c (insert z B)=r).card ≤ 2) :
    (((X.powersetCard 3).filter (B ⊆ ·)).filter (fun T => c T=r)).card ≤ 2 := by
  let S := ((X.powersetCard 3).filter (B ⊆ ·)).filter fun T => c T=r
  let Z := (X\B).filter fun z => c (insert z B)=r
  have sub : S ⊆ Z.image (fun z => insert z B) := by
    intro T h
    obtain ⟨hT,col⟩ := mem_filter.mp h
    obtain ⟨hT,contains⟩ := mem_filter.mp hT
    obtain ⟨tx,st⟩ := mem_powersetCard.mp hT
    have cs : (T\B).card=1 := by rw [card_sdiff_of_subset contains,st,sb]
    obtain ⟨z,hz⟩ := card_eq_one.mp cs
    have inD : z∈T\B := by rw [hz]; simp
    have eq : insert z B=T := by
      rw [←singleton_union,←hz,sdiff_union_of_subset contains]
    exact mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_sdiff.mpr
      ⟨tx (mem_sdiff.mp inD).1,(mem_sdiff.mp inD).2⟩,eq ▸ col⟩,eq⟩
  exact (card_le_card sub).trans (card_image_le.trans cap)

end OMA.DenseMany

namespace OMA.DenseMany
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α]


lemma adjR_symm {c : Finset α → ℝ} {a : α} {p g : Finset α} (h : (a ∈ p ∧ a ∈ g ∧ p ≠ g ∧ c p = c g ∧ (p ∩ g).card = 2)) : (a ∈ g ∧ a ∈ p ∧ g ≠ p ∧ c g = c p ∧ (g ∩ p).card = 2) :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.1.symm, by rw [inter_comm]; exact h.2.2.2.2⟩

lemma card_filter_prod {β γ : Type*} (s : Finset β) (t : Finset γ) (P : β → γ → Prop)
    [∀ a b, Decidable (P a b)] :
    ((s ×ˢ t).filter (fun x => P x.1 x.2)).card = ∑ a ∈ s, (t.filter (P a)).card := by
  rw [card_filter, sum_product]
  simp only [card_filter]

/-- A triangle through `a` shares an edge through `a` with at most two others of its colour. -/
lemma partner_le (X : Finset α) (c : Finset α → ℝ)
    (edges : ∀ B⊆X, B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2)
    {a : α} {p : Finset α} (hp : p ∈ X.powersetCard 3) (ha : a ∈ p) :
    ((X.powersetCard 3).filter ((fun v3ₑ => (a ∈ p ∧ a ∈ v3ₑ ∧ p ≠ v3ₑ ∧ c p = c v3ₑ ∧ (p ∩ v3ₑ).card = 2)))).card ≤ 2 := by
  have px := (mem_powersetCard.mp hp).1
  have sub : (X.powersetCard 3).filter ((fun v3ₑ => (a ∈ p ∧ a ∈ v3ₑ ∧ p ≠ v3ₑ ∧ c p = c v3ₑ ∧ (p ∩ v3ₑ).card = 2))) ⊆
      (p.erase a).biUnion (fun u => ((((X.powersetCard 3).filter (({a,u}:Finset α) ⊆ ·)).filter
        (fun T => c T = c p)).erase p)) := by
    intro g hg
    obtain ⟨hg3, -, ag, ne, col, int⟩ := mem_filter.mp hg
    have h1 : ((p ∩ g).erase a).card = 1 := by
      rw [card_erase_of_mem (mem_inter.mpr ⟨ha, ag⟩), int]
    obtain ⟨u, hu⟩ := card_eq_one.mp h1
    have hu' : u ∈ (p ∩ g).erase a := by rw [hu]; exact mem_singleton_self u
    obtain ⟨hua, hupg⟩ := mem_erase.mp hu'
    obtain ⟨hup, hug⟩ := mem_inter.mp hupg
    refine mem_biUnion.mpr ⟨u, mem_erase.mpr ⟨hua, hup⟩, ?_⟩
    refine mem_erase.mpr ⟨ne.symm, mem_filter.mpr ⟨mem_filter.mpr ⟨hg3, ?_⟩, col.symm⟩⟩
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact ag
    · rw [mem_singleton.mp hx]; exact hug
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  have each (u) (hu : u ∈ p.erase a) : (((((X.powersetCard 3).filter (({a,u}:Finset α) ⊆ ·)).filter
        (fun T => c T = c p)).erase p)).card ≤ 1 := by
    obtain ⟨hua, hup⟩ := mem_erase.mp hu
    have B2 : ({a,u} : Finset α).card = 2 := card_pair (Ne.symm hua)
    have BX : ({a,u} : Finset α) ⊆ X := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact px ha
      · rw [mem_singleton.mp hx]; exact px hup
    have h2 := edge_fiber X {a,u} c (c p) B2 (edges _ BX B2 _)
    have pin : p ∈ (((X.powersetCard 3).filter (({a,u}:Finset α) ⊆ ·)).filter
        (fun T => c T = c p)) := by
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hp, ?_⟩, rfl⟩
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact ha
      · rw [mem_singleton.mp hx]; exact hup
    rw [card_erase_of_mem pin]; omega
  calc ∑ u ∈ p.erase a, _ ≤ ∑ u ∈ p.erase a, 1 := sum_le_sum each
    _ = 2 := by rw [sum_const, card_erase_of_mem ha, (mem_powersetCard.mp hp).2]; rfl

/-- Ordered equal-colour pairs of triangles through a fixed pair: at most 34. -/
lemma pair_ordered_le (X B : Finset α) (c : Finset α → ℝ) (hX : X.card = 37) (bx : B ⊆ X)
    (sb : B.card = 2) (cap : ∀ r, ((X\B).filter fun z => c (insert z B)=r).card ≤ 2) :
    (((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ ((X.powersetCard 3).filter (B ⊆ ·))).filter
      (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1))).card ≤ 34 := by
  set S := (X.powersetCard 3).filter (B ⊆ ·) with hSdef
  have hS : S.card = 35 := by
    rw [hSdef, card_filter_powersetCard_subset _ _ _ bx (by omega), sb, hX]; decide
  rw [card_filter_prod S S (fun p q => q ≠ p ∧ c q = c p)]
  have eqv (p) : S.filter (fun q => q ≠ p ∧ c q = c p) = (S.filter (fun q => c q = c p)).erase p := by
    ext q; simp only [mem_filter, mem_erase]; tauto
  simp only [eqv]
  have fib (r) : (S.filter (fun q => c q = r)).card ≤ 2 := edge_fiber X B c r sb (cap r)
  have le1 (p) (hp : p ∈ S) : ((S.filter (fun q => c q = c p)).erase p).card ≤ 1 := by
    rw [card_erase_of_mem (mem_filter.mpr ⟨hp, rfl⟩ : p ∈ S.filter (fun q => c q = c p))]
    have := fib (c p); omega
  have tot : ∑ p ∈ S, ((S.filter (fun q => c q = c p)).erase p).card ≤ 35 := by
    calc _ ≤ ∑ p ∈ S, 1 := sum_le_sum le1
      _ = 35 := by simp [hS]
  have ev : Even (∑ p ∈ S, ((S.filter (fun q => c q = c p)).erase p).card) := by
    rw [← sum_fiberwise_of_maps_to (g := c) (t := S.image c) (fun p hp => mem_image_of_mem c hp)]
    apply even_sum
    intro r _
    have h (p) (hp : p ∈ S.filter (fun p => c p = r)) :
        ((S.filter (fun q => c q = c p)).erase p).card = (S.filter (fun q => c q = r)).card - 1 := by
      obtain ⟨hp, e⟩ := mem_filter.mp hp
      rw [e, card_erase_of_mem (mem_filter.mpr ⟨hp, e⟩)]
    rw [sum_congr rfl h, sum_const, smul_eq_mul]
    exact Nat.even_mul_pred_self _
  obtain ⟨k, hk⟩ := ev
  omega

/-- Two distinct faces of a four-set share an edge and span it. -/
lemma two_faces {Q p q : Finset α} (hQ : Q.card = 4) (hp : p ⊆ Q) (hq : q ⊆ Q)
    (p3 : p.card = 3) (q3 : q.card = 3) (ne : p ≠ q) : (p ∩ q).card = 2 ∧ p ∪ q = Q := by
  have u := card_union_add_card_inter p q
  have le4 := card_le_card (union_subset hp hq)
  have lt3 : (p ∩ q).card ≠ 3 := by
    intro h
    have e1 := eq_of_subset_of_card_le (inter_subset_left (s₁ := p) (s₂ := q)) (by omega)
    have e2 := eq_of_subset_of_card_le (inter_subset_right (s₁ := p) (s₂ := q)) (by omega)
    exact ne (e1.symm.trans e2)
  have le3 : (p ∩ q).card ≤ 3 := p3 ▸ card_le_card inter_subset_left
  refine ⟨by omega, eq_of_subset_of_card_le (union_subset hp hq) (by omega)⟩







lemma adj_upper (X : Finset α) (c : Finset α → ℝ) (hX : X.card = 37)
    (edges : ∀ B⊆X, B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2) :
    (((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).card ≤ 22644 := by
  have sub : ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2)) ⊆ (X.powersetCard 2).biUnion (fun B =>
      ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ ((X.powersetCard 3).filter (B ⊆ ·))).filter
        (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1))) := by
    intro x hx
    obtain ⟨hx, ne, col, int⟩ := mem_filter.mp hx
    obtain ⟨h1, h2⟩ := mem_product.mp hx
    refine mem_biUnion.mpr ⟨x.1 ∩ x.2, mem_powersetCard.mpr
      ⟨inter_subset_left.trans (mem_powersetCard.mp h1).1, int⟩, ?_⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨h1, inter_subset_left⟩,
      mem_filter.mpr ⟨h2, inter_subset_right⟩⟩, ne, col⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  calc _ ≤ ∑ B ∈ X.powersetCard 2, 34 := sum_le_sum (fun B hB => by
          obtain ⟨bx, sb⟩ := mem_powersetCard.mp hB
          exact pair_ordered_le X B c hX bx sb (edges B bx sb))
    _ = 22644 := by
          rw [sum_const, card_powersetCard, hX, smul_eq_mul, show Nat.choose 37 2 = 666 by decide]

lemma adj_lower (X : Finset α) (c : Finset α → ℝ) :
    2 * ((X.powersetCard 4).filter (fun Q => ¬ Set.InjOn c (Q.powersetCard 3 : Set (Finset α)))).card
      + 4 * (((X.powersetCard 4).filter (fun Q₀ => 6 ≤ ((((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).filter (fun x₁ => x₁.1 ∪ x₁.2 = Q₀)).card))).card ≤ (((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).card := by
  have maps : ∀ x ∈ ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2)), x.1 ∪ x.2 ∈ X.powersetCard 4 := by
    intro x hx
    obtain ⟨hx, -, -, int⟩ := mem_filter.mp hx
    obtain ⟨h1, h2⟩ := mem_product.mp hx
    obtain ⟨s1, c1⟩ := mem_powersetCard.mp h1
    obtain ⟨s2, c2⟩ := mem_powersetCard.mp h2
    have u := card_union_add_card_inter x.1 x.2
    exact mem_powersetCard.mpr ⟨union_subset s1 s2, by omega⟩
  rw [card_eq_sum_card_fiberwise maps, card_filter, card_filter, mul_sum, mul_sum,
    ← sum_add_distrib]
  apply sum_le_sum
  intro Q hQ
  obtain ⟨qx, q4⟩ := mem_powersetCard.mp hQ
  by_cases six : 6 ≤ ((((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).filter (fun x => x.1 ∪ x.2 = Q)).card
  · rw [if_pos six]; split_ifs <;> omega
  · rw [if_neg six]
    by_cases bad : ¬ Set.InjOn c (Q.powersetCard 3 : Set (Finset α))
    · rw [if_pos bad]
      simp only [Set.InjOn, not_forall] at bad
      obtain ⟨p, hp, q, hq, col, ne⟩ := bad
      have hp' := mem_powersetCard.mp (mem_coe.mp hp)
      have hq' := mem_powersetCard.mp (mem_coe.mp hq)
      obtain ⟨int, un⟩ := two_faces q4 hp'.1 hq'.1 hp'.2 hq'.2 ne
      have p3 : p ∈ X.powersetCard 3 := mem_powersetCard.mpr ⟨hp'.1.trans qx, hp'.2⟩
      have q3 : q ∈ X.powersetCard 3 := mem_powersetCard.mpr ⟨hq'.1.trans qx, hq'.2⟩
      have sub : ({(p,q),(q,p)} : Finset (Finset α × Finset α)) ⊆
          (((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).filter (fun x => x.1 ∪ x.2 = Q) := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨p3, q3⟩, Ne.symm ne, col.symm,
            int⟩, un⟩
        · rw [mem_singleton.mp hx]
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨q3, p3⟩, ne, col,
            by rw [inter_comm]; exact int⟩, by rw [union_comm]; exact un⟩
      have two : ({(p,q),(q,p)} : Finset (Finset α × Finset α)).card = 2 :=
        card_pair (fun h => ne (Prod.mk.inj h).1)
      have := card_le_card sub
      omega
    · rw [if_neg bad]; omega

lemma tri_bound (X : Finset α) (c : Finset α → ℝ)
    (edges : ∀ B⊆X, B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2) :
    ((X ×ˢ X.powersetCard 3).filter (fun x => x.1 ∈ x.2 ∧ 2 ≤ (((((X.powersetCard 3).filter (x.1 ∈ ·))).filter (fun w₀ => (x.1 ∈ x.2 ∧ x.1 ∈ w₀ ∧ x.2 ≠ w₀ ∧ c x.2 = c w₀ ∧ (x.2 ∩ w₀).card = 2)))).card ∧
      ¬ (∃ w₁ ∈ ((((X.powersetCard 3).filter (x.1 ∈ ·))).filter (fun w₀ => (x.1 ∈ x.2 ∧ x.1 ∈ w₀ ∧ x.2 ≠ w₀ ∧ c x.2 = c w₀ ∧ (x.2 ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (x.1 ∈ ·))).filter (fun w₀ => (x.1 ∈ x.2 ∧ x.1 ∈ w₀ ∧ x.2 ≠ w₀ ∧ c x.2 = c w₀ ∧ (x.2 ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))).card ≤ 16 * (((X.powersetCard 4).filter (fun Q₀ => 6 ≤ ((((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).filter (fun x₁ => x₁.1 ∪ x₁.2 = Q₀)).card))).card := by
  have sub : (X ×ˢ X.powersetCard 3).filter (fun x => x.1 ∈ x.2 ∧ 2 ≤ (((((X.powersetCard 3).filter (x.1 ∈ ·))).filter (fun w₀ => (x.1 ∈ x.2 ∧ x.1 ∈ w₀ ∧ x.2 ≠ w₀ ∧ c x.2 = c w₀ ∧ (x.2 ∩ w₀).card = 2)))).card ∧
      ¬ (∃ w₁ ∈ ((((X.powersetCard 3).filter (x.1 ∈ ·))).filter (fun w₀ => (x.1 ∈ x.2 ∧ x.1 ∈ w₀ ∧ x.2 ≠ w₀ ∧ c x.2 = c w₀ ∧ (x.2 ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (x.1 ∈ ·))).filter (fun w₀ => (x.1 ∈ x.2 ∧ x.1 ∈ w₀ ∧ x.2 ≠ w₀ ∧ c x.2 = c w₀ ∧ (x.2 ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)) ⊆ (((X.powersetCard 4).filter (fun Q₀ => 6 ≤ ((((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).filter (fun x₁ => x₁.1 ∪ x₁.2 = Q₀)).card))).biUnion (fun Q => Q ×ˢ Q.powersetCard 3) := by
    intro x hx
    obtain ⟨hx, ag, two, ng⟩ := mem_filter.mp hx
    obtain ⟨-, hg⟩ := mem_product.mp hx
    obtain ⟨gx, g3⟩ := mem_powersetCard.mp hg
    obtain ⟨p, hp, q, hq, pq⟩ := one_lt_card.mp (show 1 < (((((X.powersetCard 3).filter (x.1 ∈ ·))).filter (fun w₀ => (x.1 ∈ x.2 ∧ x.1 ∈ w₀ ∧ x.2 ≠ w₀ ∧ c x.2 = c w₀ ∧ (x.2 ∩ w₀).card = 2)))).card by omega)
    have pqi : (p ∩ q).card = 2 := by
      by_contra h; exact ng ⟨p, hp, q, hq, pq, h⟩
    obtain ⟨hpG, adp⟩ := mem_filter.mp hp
    obtain ⟨hqG, adq⟩ := mem_filter.mp hq
    obtain ⟨hp3, -⟩ := mem_filter.mp hpG
    obtain ⟨hq3, -⟩ := mem_filter.mp hqG
    obtain ⟨px, p3⟩ := mem_powersetCard.mp hp3
    obtain ⟨qx, q3⟩ := mem_powersetCard.mp hq3
    obtain ⟨-, -, gp, cgp, igp⟩ := adp
    obtain ⟨-, -, gq, cgq, igq⟩ := adq
    -- q lies in g ∪ p
    have qsub : q ⊆ x.2 ∪ p := by
      by_contra hn
      have lt : (q ∩ (x.2 ∪ p)).card < 3 := by
        by_contra h
        have e := eq_of_subset_of_card_le (inter_subset_left : q ∩ (x.2 ∪ p) ⊆ q)
          (by omega : q.card ≤ (q ∩ (x.2 ∪ p)).card)
        exact hn (by rw [← e]; exact inter_subset_right)
      rw [inter_union_distrib_left] at lt
      have u := card_union_add_card_inter (q ∩ x.2) (q ∩ p)
      rw [inter_comm q x.2, inter_comm q p] at u lt
      have e : (x.2 ∩ q) ∩ (p ∩ q) = x.2 ∩ p := eq_of_subset_of_card_le
        (fun z hz => mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hz).1).1,
          (mem_inter.mp (mem_inter.mp hz).2).1⟩) (by omega)
      have Bq : x.2 ∩ p ⊆ q := fun z hz => by
        rw [← e] at hz; exact (mem_inter.mp (mem_inter.mp hz).1).2
      have BX : x.2 ∩ p ⊆ X := inter_subset_left.trans gx
      have fib := edge_fiber X (x.2 ∩ p) c (c x.2) igp (edges _ BX igp _)
      have three : ({x.2, p, q} : Finset (Finset α)) ⊆
          ((X.powersetCard 3).filter ((x.2 ∩ p) ⊆ ·)).filter (fun T => c T = c x.2) := by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact mem_filter.mpr ⟨mem_filter.mpr ⟨hg, inter_subset_left⟩, rfl⟩
        rcases mem_insert.mp hz with rfl | hz
        · exact mem_filter.mpr ⟨mem_filter.mpr ⟨hp3, inter_subset_right⟩, cgp.symm⟩
        · rw [mem_singleton.mp hz]
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨hq3, Bq⟩, cgq.symm⟩
      have c3 : ({x.2, p, q} : Finset (Finset α)).card = 3 :=
        card_eq_three.mpr ⟨_, _, _, gp, gq, pq, rfl⟩
      have := card_le_card three
      omega
    have Q4 : (x.2 ∪ p).card = 4 := by have := card_union_add_card_inter x.2 p; omega
    set Q := x.2 ∪ p with hQ
    have QX : Q ⊆ X := union_subset gx px
    have facts : ∀ u ∈ ({x.2, p, q} : Finset (Finset α)),
        u ∈ X.powersetCard 3 ∧ u ⊆ Q ∧ c u = c x.2 := by
      intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact ⟨hg, subset_union_left, rfl⟩
      rcases mem_insert.mp hu with rfl | hu
      · exact ⟨hp3, subset_union_right, cgp.symm⟩
      · rw [mem_singleton.mp hu]; exact ⟨hq3, qsub, cgq.symm⟩
    have off : ({x.2, p, q} : Finset (Finset α)).offDiag ⊆
        (((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).filter (fun y => y.1 ∪ y.2 = Q) := by
      intro y hy
      obtain ⟨h1, h2, ne⟩ := mem_offDiag.mp hy
      obtain ⟨u3, uQ, cu⟩ := facts _ h1
      obtain ⟨v3, vQ, cv⟩ := facts _ h2
      obtain ⟨int, un⟩ := two_faces Q4 uQ vQ (mem_powersetCard.mp u3).2
        (mem_powersetCard.mp v3).2 ne
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨u3, v3⟩, Ne.symm ne,
        cv.trans cu.symm, int⟩, un⟩
    have c3 : ({x.2, p, q} : Finset (Finset α)).card = 3 :=
      card_eq_three.mpr ⟨_, _, _, gp, gq, pq, rfl⟩
    have six := card_le_card off
    rw [offDiag_card, c3] at six
    refine mem_biUnion.mpr ⟨Q, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨QX, Q4⟩, by omega⟩, ?_⟩
    exact mem_product.mpr ⟨subset_union_left ag, mem_powersetCard.mpr ⟨subset_union_left, g3⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  calc _ ≤ ∑ Q ∈ ((X.powersetCard 4).filter (fun Q₀ => 6 ≤ ((((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).filter (fun x₁ => x₁.1 ∪ x₁.2 = Q₀)).card)), 16 := sum_le_sum (fun Q hQ => by
          have q4 := (mem_powersetCard.mp (mem_filter.mp hQ).1).2
          rw [card_product, card_powersetCard, q4]; decide)
    _ = 16 * (((X.powersetCard 4).filter (fun Q₀ => 6 ≤ ((((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).filter (fun x₁ => x₁.1 ∪ x₁.2 = Q₀)).card))).card := by rw [sum_const, smul_eq_mul, mul_comm]

end OMA.DenseMany

namespace OMA.DenseMany
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α]

/-- A third triangle through `a` sharing edges with two equal-colour triangles that meet only
in `a` closes a bad four-set inside their union. -/
lemma no_middle {X : Finset α} {c : Finset α → ℝ} {a : α} {u v Y : Finset α}
    (u3 : u ∈ X.powersetCard 3) (uv : u ∩ v = {a}) (un : u ∪ v = Y)
    (clean : ∀ g ∈ X.powersetCard 3, ∀ h ∈ X.powersetCard 3, g ≠ h → c g = c h →
      (g ∪ h).card = 4 → ¬ g ∪ h ⊆ Y) :
    ¬ ∃ h ∈ X.powersetCard 3, (a ∈ u ∧ a ∈ h ∧ u ≠ h ∧ c u = c h ∧ (u ∩ h).card = 2) ∧ (a ∈ v ∧ a ∈ h ∧ v ≠ h ∧ c v = c h ∧ (v ∩ h).card = 2) := by
  rintro ⟨h, h3, ⟨-, -, uh, cuh, iuh⟩, ⟨-, -, -, -, ivh⟩⟩
  have hc := (mem_powersetCard.mp h3).2
  have uc := (mem_powersetCard.mp u3).2
  have hu : (h ∩ u).card = 2 := by rw [inter_comm]; exact iuh
  have hv : (h ∩ v).card = 2 := by rw [inter_comm]; exact ivh
  have i1 : (h ∩ u) ∩ (h ∩ v) ⊆ u ∩ v := fun z hz => mem_inter.mpr
    ⟨(mem_inter.mp (mem_inter.mp hz).1).2, (mem_inter.mp (mem_inter.mp hz).2).2⟩
  have i2 := card_le_card i1
  rw [uv, card_singleton] at i2
  have uu := card_union_add_card_inter (h ∩ u) (h ∩ v)
  have e : (h ∩ u) ∪ (h ∩ v) = h :=
    eq_of_subset_of_card_le (union_subset inter_subset_left inter_subset_left) (by omega)
  have hsub : h ⊆ u ∪ v := by
    intro z hz
    rw [← e] at hz
    rcases mem_union.mp hz with hz | hz
    · exact mem_union_left _ (mem_inter.mp hz).2
    · exact mem_union_right _ (mem_inter.mp hz).2
  have c4 : (u ∪ h).card = 4 := by have := card_union_add_card_inter u h; omega
  exact clean u u3 h h3 uh cuh c4 (by rw [← un]; exact union_subset subset_union_left hsub)

/-- The refined vertex budget. -/
lemma vertex_bound (X : Finset α) (c : Finset α → ℝ) (hX : X.card = 37)
    (edges : ∀ B⊆X, B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2)
    {a : α} (ha : a ∈ X) (Ea : Finset (Finset α)) (p q : Finset α → Finset α)
    (hE : ∀ Y ∈ Ea, p Y ∈ X.powersetCard 3 ∧ q Y ∈ X.powersetCard 3 ∧ c (p Y) = c (q Y) ∧
       p Y ∩ q Y = {a} ∧ p Y ∪ q Y = Y)
    (clean : ∀ Y ∈ Ea, ∀ g ∈ X.powersetCard 3, ∀ h ∈ X.powersetCard 3, g ≠ h → c g = c h →
       (g ∪ h).card = 4 → ¬ g ∪ h ⊆ Y) :
    2 * Ea.card + 2 * ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ≤
      ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 1) + 630 +
      ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun g => 2 ≤ (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ∧ ¬ (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))).card := by
  set G := ((X.powersetCard 3).filter (a ∈ ·)) with hG
  have G3 : ∀ g ∈ G, g ∈ X.powersetCard 3 ∧ a ∈ g := fun g hg => mem_filter.mp hg
  have Gcard : G.card = 630 := by
    have e : G = (X.powersetCard 3).filter ({a} ⊆ ·) := by
      rw [hG]; exact filter_congr (fun T _ => singleton_subset_iff.symm)
    rw [e, card_filter_powersetCard_subset _ _ _ (singleton_subset_iff.mpr ha) (by simp), hX,
      card_singleton]; decide
  have Ale : ∀ g ∈ G, (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ≤ 2 := by
    intro g hg
    exact (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans
      (partner_le X c edges (G3 g hg).1 (G3 g hg).2)
  let N (g : Finset α) := (G.filter (fun q => c q = c g)).erase g
  let W (g : Finset α) := (N g).filter (fun q => (g ∩ q).card ≠ 2 ∧
    ∃ h ∈ X.powersetCard 3, (a ∈ g ∧ a ∈ h ∧ g ≠ h ∧ c g = c h ∧ (g ∩ h).card = 2) ∧ (a ∈ q ∧ a ∈ h ∧ q ≠ h ∧ c q = c h ∧ (q ∩ h).card = 2))
  let Eg (g : Finset α) := Ea.filter (fun Y => p Y = g ∨ q Y = g)
  have aE : ∀ Y ∈ Ea, a ∈ p Y ∧ a ∈ q Y := by
    intro Y hY
    have : a ∈ p Y ∩ q Y := by rw [(hE Y hY).2.2.2.1]; exact mem_singleton_self a
    exact mem_inter.mp this
  -- step 1: three disjoint kinds of partners
  have step1 : ∀ g ∈ G, (Eg g).card + (W g).card + (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ≤ (N g).card := by
    intro g hg
    obtain ⟨g3, ag⟩ := G3 g hg
    have splitN := card_filter_add_card_filter_not (s := N g) (fun q => (g ∩ q).card = 2)
    have splitM := card_filter_add_card_filter_not
      (s := (N g).filter (fun q => ¬ (g ∩ q).card = 2))
      (fun q => ∃ h ∈ X.powersetCard 3, (a ∈ g ∧ a ∈ h ∧ g ≠ h ∧ c g = c h ∧ (g ∩ h).card = 2) ∧ (a ∈ q ∧ a ∈ h ∧ q ≠ h ∧ c q = c h ∧ (q ∩ h).card = 2))
    have hA : (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ≤ ((N g).filter (fun q => (g ∩ q).card = 2)).card := by
      apply card_le_card
      intro q hq
      obtain ⟨hqG, adj⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨adj.2.2.1.symm, mem_filter.mpr ⟨hqG, adj.2.2.2.1.symm⟩⟩,
        adj.2.2.2.2⟩
    have hW : W g = ((N g).filter (fun q => ¬ (g ∩ q).card = 2)).filter
        (fun q => ∃ h ∈ X.powersetCard 3, (a ∈ g ∧ a ∈ h ∧ g ≠ h ∧ c g = c h ∧ (g ∩ h).card = 2) ∧ (a ∈ q ∧ a ∈ h ∧ q ≠ h ∧ c q = c h ∧ (q ∩ h).card = 2)) := by
      simp only [W, filter_filter]
    let other (Y : Finset α) := if p Y = g then q Y else p Y
    have key : ∀ Y ∈ Eg g, other Y ∈ X.powersetCard 3 ∧ c (other Y) = c g ∧
        g ∩ other Y = {a} ∧ g ∪ other Y = Y := by
      intro Y hY
      obtain ⟨hYE, hg'⟩ := mem_filter.mp hY
      obtain ⟨p3, q3, col, int, un⟩ := hE Y hYE
      by_cases e : p Y = g
      · simp only [other, if_pos e]
        refine ⟨q3, ?_, ?_, ?_⟩ <;> rw [← e]
        · exact col.symm
        · exact int
        · exact un
      · have e2 : q Y = g := hg'.resolve_left e
        simp only [other, if_neg e]
        refine ⟨p3, ?_, ?_, ?_⟩ <;> rw [← e2]
        · exact col
        · rw [inter_comm]; exact int
        · rw [union_comm]; exact un
    have hEle : (Eg g).card ≤ (((N g).filter (fun q => ¬ (g ∩ q).card = 2)).filter
        (fun q => ¬ ∃ h ∈ X.powersetCard 3, (a ∈ g ∧ a ∈ h ∧ g ≠ h ∧ c g = c h ∧ (g ∩ h).card = 2) ∧ (a ∈ q ∧ a ∈ h ∧ q ≠ h ∧ c q = c h ∧ (q ∩ h).card = 2))).card := by
      apply card_le_card_of_injOn other
      · intro Y hY
        obtain ⟨o3, oc, oi, ou⟩ := key Y hY
        have hYE := (mem_filter.mp hY).1
        have ao : a ∈ other Y := by
          have : a ∈ g ∩ other Y := by rw [oi]; exact mem_singleton_self a
          exact (mem_inter.mp this).2
        have ne : other Y ≠ g := by
          intro h
          rw [h, inter_self] at oi
          have := (mem_powersetCard.mp g3).2
          rw [oi, card_singleton] at this
          omega
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨ne, mem_filter.mpr
          ⟨mem_filter.mpr ⟨o3, ao⟩, oc⟩⟩, by rw [oi, card_singleton]; omega⟩, ?_⟩
        exact no_middle g3 oi ou (clean Y hYE)
      · intro Y hY Z hZ e
        rw [← (key Y hY).2.2.2, ← (key Z hZ).2.2.2]
        exact congrArg (g ∪ ·) e
    rw [hW]
    omega
  -- step 2: each E-set is counted at both of its triangles
  have step2 : 2 * Ea.card ≤ ∑ g ∈ G, (Eg g).card := by
    rw [exchange G Ea (fun g Y => p Y = g ∨ q Y = g)]
    calc 2 * Ea.card = ∑ Y ∈ Ea, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum (fun Y hY => by
          obtain ⟨p3, q3, -, int, -⟩ := hE Y hY
          have ne : p Y ≠ q Y := by
            intro h
            rw [h, inter_self] at int
            have := (mem_powersetCard.mp q3).2
            rw [int, card_singleton] at this
            omega
          have sub : ({p Y, q Y} : Finset (Finset α)) ⊆ G.filter (fun g => p Y = g ∨ q Y = g) := by
            intro z hz
            rcases mem_insert.mp hz with rfl | hz
            · exact mem_filter.mpr ⟨mem_filter.mpr ⟨p3, (aE Y hY).1⟩, Or.inl rfl⟩
            · rw [mem_singleton.mp hz]
              exact mem_filter.mpr ⟨mem_filter.mpr ⟨q3, (aE Y hY).2⟩, Or.inr rfl⟩
          have := card_le_card sub
          rw [card_pair ne] at this
          exact this)
  -- step 4: middles with disjoint ends are paid by W
  have step4 : ∑ g ∈ G, (if (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2) then 1 else 0) ≤ ∑ g ∈ G, (W g).card := by
    have h4a : ∀ g ∈ G, 2 * (if (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2) then 1 else 0) ≤
        (G.filter (fun q => (a ∈ g ∧ a ∈ q ∧ g ≠ q ∧ c g = c q ∧ (g ∩ q).card = 2) ∧ (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))).card := by
      intro g hg
      split_ifs with hgood
      · obtain ⟨q1, h1, q2, h2, ne, -⟩ := id hgood
        have sub : ({q1, q2} : Finset (Finset α)) ⊆
            G.filter (fun q => (a ∈ g ∧ a ∈ q ∧ g ≠ q ∧ c g = c q ∧ (g ∩ q).card = 2) ∧ (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)) := by
          intro z hz
          rcases mem_insert.mp hz with rfl | hz
          · exact mem_filter.mpr ⟨(mem_filter.mp h1).1, (mem_filter.mp h1).2, hgood⟩
          · rw [mem_singleton.mp hz]
            exact mem_filter.mpr ⟨(mem_filter.mp h2).1, (mem_filter.mp h2).2, hgood⟩
        have := card_le_card sub
        rw [card_pair ne] at this
        omega
      · simp
    have h4b : ∀ q ∈ G, (G.filter (fun g => (a ∈ g ∧ a ∈ q ∧ g ≠ q ∧ c g = c q ∧ (g ∩ q).card = 2) ∧ (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))).card ≤
        2 * (W q).card := by
      intro q hq
      by_cases emp : G.filter (fun g => (a ∈ g ∧ a ∈ q ∧ g ≠ q ∧ c g = c q ∧ (g ∩ q).card = 2) ∧ (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)) = ∅
      · rw [emp, card_empty]; exact Nat.zero_le _
      · obtain ⟨g, hg⟩ := nonempty_iff_ne_empty.mpr emp
        obtain ⟨hgG, adj, q1, h1, q2, h2, ne12, i12⟩ := mem_filter.mp hg
        have le2 : (G.filter (fun g => (a ∈ g ∧ a ∈ q ∧ g ≠ q ∧ c g = c q ∧ (g ∩ q).card = 2) ∧ (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))).card ≤ 2 := by
          refine (card_le_card ?_).trans (Ale q hq)
          intro g' hg'
          obtain ⟨hg'G, adj', -⟩ := mem_filter.mp hg'
          exact mem_filter.mpr ⟨hg'G, adjR_symm adj'⟩
        have qAp : q ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))) := mem_filter.mpr ⟨hq, adj⟩
        have hAg := Ale g hgG
        have memW : ∀ u v, u ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))) → v ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))) → u ≠ v → (u ∩ v).card ≠ 2 →
            v ∈ W u := by
          intro u v hu hv ne i
          obtain ⟨huG, au⟩ := mem_filter.mp hu
          obtain ⟨hvG, av⟩ := mem_filter.mp hv
          exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne.symm, mem_filter.mpr
            ⟨hvG, av.2.2.2.1.symm.trans au.2.2.2.1⟩⟩, i, g, (G3 g hgG).1, adjR_symm au,
            adjR_symm av⟩
        have one : q = q1 ∨ q = q2 := by
          by_contra hcon
          push Not at hcon
          have sub : ({q, q1, q2} : Finset (Finset α)) ⊆ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))) := by
            intro z hz
            rcases mem_insert.mp hz with rfl | hz
            · exact qAp
            rcases mem_insert.mp hz with rfl | hz
            · exact h1
            · rw [mem_singleton.mp hz]; exact h2
          have c3 : ({q, q1, q2} : Finset (Finset α)).card = 3 :=
            card_eq_three.mpr ⟨_, _, _, hcon.1, hcon.2, ne12, rfl⟩
          have := card_le_card sub
          omega
        have Wpos : (W q).Nonempty := by
          rcases one with e | e
          · exact ⟨q2, by rw [e]; exact memW q1 q2 h1 h2 ne12 i12⟩
          · exact ⟨q1, by rw [e]; exact memW q2 q1 h2 h1 ne12.symm (by rw [inter_comm]; exact i12)⟩
        have := card_pos.mpr Wpos
        omega
    have s1 := sum_le_sum h4a
    rw [exchange G G (fun g q => (a ∈ g ∧ a ∈ q ∧ g ≠ q ∧ c g = c q ∧ (g ∩ q).card = 2) ∧ (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))] at s1
    have s2 := sum_le_sum h4b
    rw [← mul_sum] at s1 s2
    omega
  -- step 5: per-edge inequality
  have step5' : ∀ g ∈ G, (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ≤ 1 + (if (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2) then 1 else 0) +
      (if 2 ≤ (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ∧ ¬ (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2) then 1 else 0) := by
    intro g hg
    have := Ale g hg
    by_cases hg2 : (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)
    · rw [if_pos hg2, if_neg (fun h => h.2 hg2)]; omega
    · rw [if_neg hg2]
      by_cases h2 : 2 ≤ (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card
      · rw [if_pos ⟨h2, hg2⟩]; omega
      · rw [if_neg (fun h => h2 h.1)]; omega
  have s5 := sum_le_sum step5'
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, Gcard] at s5
  have htri : (∑ g ∈ G, if 2 ≤ (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ∧ ¬ (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2) then 1 else 0) =
      (G.filter (fun g => 2 ≤ (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ∧ ¬ (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))).card := (card_filter _ _).symm
  have s1 := sum_le_sum step1
  simp only [sum_add_distrib] at s1
  have hN : ∀ g ∈ G, (N g).card = (G.filter (fun q => c q = c g)).card - 1 := by
    intro g hg
    exact card_erase_of_mem (mem_filter.mpr ⟨hg, rfl⟩ : g ∈ G.filter (fun q => c q = c g))
  rw [sum_congr rfl hN] at s1
  simp only [← hG] at *
  omega

end OMA.DenseMany

namespace OMA.DenseMany
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α]

lemma Gv_card (X : Finset α) (hX : X.card = 37) {a : α} (ha : a ∈ X) : (((X.powersetCard 3).filter (a ∈ ·))).card = 630 := by
  have e : ((X.powersetCard 3).filter (a ∈ ·)) = (X.powersetCard 3).filter ({a} ⊆ ·) := by
    exact filter_congr (fun T _ => singleton_subset_iff.symm)
  rw [e, card_filter_powersetCard_subset _ _ _ (singleton_subset_iff.mpr ha) (by simp), hX,
    card_singleton]; decide

/-- Refined count: a colouring with at most two completions per pair and colour whose dense
excess is below `37 * 630` has a rainbow five-set. -/
theorem rainbow_refined (X : Finset α) (c : Finset α → ℝ) (hX : X.card=37)
    (edges : ∀ B⊆X, B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2)
    (thin : ∑ a ∈ X, ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 12) < 23310) :
    ∃ Y⊆X, Y.card=5 ∧ Set.InjOn c (Y.powersetCard 3 : Set (Finset α)) := by
  by_contra! no
  set D := (X.powersetCard 4).filter
    (fun Q => ¬ Set.InjOn c (Q.powersetCard 3 : Set (Finset α))) with hD
  set E := (X.powersetCard 5).filter fun Y => ¬ ∃ d∈D, d⊆Y with hEdef
  have dX : D ⊆ X.powersetCard 4 := filter_subset _ _
  have pick (Y : Finset α) (hY : Y ∈ E) :
      ∃ p q : Finset α, p ∈ X.powersetCard 3 ∧ q ∈ X.powersetCard 3 ∧
        c p = c q ∧ (p ∩ q).card = 1 ∧ p ∪ q = Y := by
    obtain ⟨hY5, nod⟩ := mem_filter.mp hY
    obtain ⟨yx, sy⟩ := mem_powersetCard.mp hY5
    have hb := no Y yx sy
    simp only [Set.InjOn, not_forall] at hb
    obtain ⟨p, hp, q, hq, col, ne⟩ := hb
    obtain ⟨py, sp⟩ := mem_powersetCard.mp (mem_coe.mp hp)
    obtain ⟨qy, sq⟩ := mem_powersetCard.mp (mem_coe.mp hq)
    have un : p ∪ q ⊆ Y := union_subset py qy
    have u := card_union_add_card_inter p q
    have le3 : (p ∩ q).card ≤ 2 := by
      by_contra h
      have e1 := eq_of_subset_of_card_le (inter_subset_left (s₁ := p) (s₂ := q)) (by omega)
      have e2 := eq_of_subset_of_card_le (inter_subset_right (s₁ := p) (s₂ := q)) (by omega)
      exact ne (e1.symm.trans e2)
    have not2 : (p ∩ q).card ≠ 2 := by
      intro h2
      apply nod
      refine ⟨p ∪ q, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨un.trans yx, by omega⟩, ?_⟩, un⟩
      intro inj
      exact ne (inj (mem_powersetCard.mpr ⟨subset_union_left, sp⟩)
        (mem_powersetCard.mpr ⟨subset_union_right, sq⟩) col)
    have le5 := card_le_card un
    refine ⟨p, q, mem_powersetCard.mpr ⟨py.trans yx, sp⟩, mem_powersetCard.mpr ⟨qy.trans yx, sq⟩,
      col, by omega, eq_of_subset_of_card_le un (by omega)⟩
  choose! p q pair using pick
  let Ea (a : α) := E.filter (fun Y => a ∈ p Y ∩ q Y)
  have clean : ∀ Y ∈ E, ∀ g ∈ X.powersetCard 3, ∀ h ∈ X.powersetCard 3, g ≠ h → c g = c h →
      (g ∪ h).card = 4 → ¬ g ∪ h ⊆ Y := by
    intro Y hY g hg h hh ne col c4 sub
    obtain ⟨hY5, nod⟩ := mem_filter.mp hY
    apply nod
    refine ⟨g ∪ h, mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨sub.trans (mem_powersetCard.mp hY5).1, c4⟩, ?_⟩, sub⟩
    intro inj
    exact ne (inj (mem_powersetCard.mpr ⟨subset_union_left, (mem_powersetCard.mp hg).2⟩)
      (mem_powersetCard.mpr ⟨subset_union_right, (mem_powersetCard.mp hh).2⟩) col)
  have vb : ∀ a ∈ X, 2 * (Ea a).card + 2 * ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ≤
      ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 1) + 630 +
      ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun g => 2 ≤ (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ∧ ¬ (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))).card := by
    intro a ha
    apply vertex_bound X c hX edges ha (Ea a) p q
    · intro Y hY
      obtain ⟨hYE, aI⟩ := mem_filter.mp hY
      obtain ⟨p3, q3, col, i1, un⟩ := pair Y hYE
      obtain ⟨b, hb⟩ := card_eq_one.mp i1
      rw [hb, mem_singleton] at aI
      rw [← aI] at hb
      exact ⟨p3, q3, col, hb, un⟩
    · intro Y hY
      exact clean Y (mem_filter.mp hY).1
  -- summing over vertices
  have sumE : ∑ a ∈ X, (Ea a).card = E.card := by
    change (∑ a ∈ X, (E.filter (fun Y => a ∈ p Y ∩ q Y)).card) = _
    rw [exchange X E (fun a Y => a ∈ p Y ∩ q Y)]
    rw [card_eq_sum_ones E]
    apply sum_congr rfl
    intro Y hY
    obtain ⟨p3, -, -, i1, -⟩ := pair Y hY
    have : X.filter (fun a => a ∈ p Y ∩ q Y) = p Y ∩ q Y := by
      ext z
      simp only [mem_filter]
      exact ⟨And.right, fun h => ⟨(mem_powersetCard.mp p3).1 (mem_inter.mp h).1, h⟩⟩
    rw [this, i1]
  have sumA : 2 * (((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).card ≤ ∑ a ∈ X, ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card := by
    have step (a : α) : ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card =
        ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x => (a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2))).card := by
      rw [card_filter_prod (X.powersetCard 3) (X.powersetCard 3) ((fun v2ₑ v3ₑ => (a ∈ v2ₑ ∧ a ∈ v3ₑ ∧ v2ₑ ≠ v3ₑ ∧ c v2ₑ = c v3ₑ ∧ (v2ₑ ∩ v3ₑ).card = 2)))]
      rw [← sum_filter_add_sum_filter_not (X.powersetCard 3) (a ∈ ·)]
      have z : ∑ g ∈ (X.powersetCard 3).filter (fun g => ¬ a ∈ g),
          ((X.powersetCard 3).filter ((fun v3ₑ => (a ∈ g ∧ a ∈ v3ₑ ∧ g ≠ v3ₑ ∧ c g = c v3ₑ ∧ (g ∩ v3ₑ).card = 2)))).card = 0 := by
        apply sum_eq_zero
        intro g hg
        apply card_eq_zero.mpr
        apply filter_eq_empty_iff.mpr
        intro x _ h
        exact (mem_filter.mp hg).2 h.1
      rw [z, add_zero]
      apply sum_congr rfl
      intro g hg
      congr 1
      ext x
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.2.1⟩, h.2⟩⟩
    simp only [step]
    rw [exchange X (X.powersetCard 3 ×ˢ X.powersetCard 3) (fun a x => (a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2))]
    rw [card_eq_sum_ones, mul_sum]
    have hsub : (X.powersetCard 3 ×ˢ X.powersetCard 3).filter
        (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2) ⊆
        X.powersetCard 3 ×ˢ X.powersetCard 3 := filter_subset _ _
    refine le_trans ?_ (sum_le_sum_of_subset hsub)
    apply sum_le_sum
    intro x hx
    obtain ⟨hx, ne, col, int⟩ := mem_filter.mp hx
    obtain ⟨h1, -⟩ := mem_product.mp hx
    have : X.filter (fun a => (a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2)) = x.1 ∩ x.2 := by
      ext z
      simp only [mem_filter, mem_inter]
      constructor
      · intro h; exact ⟨h.2.1, h.2.2.1⟩
      · intro h
        exact ⟨(mem_powersetCard.mp h1).1 h.1, h.1, h.2, Ne.symm ne, col.symm, int⟩
    rw [this, int]
    omega
  have sumN : ∑ a ∈ X, ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 1) ≤
      256410 + ∑ a ∈ X, ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 12) := by
    have per (a : α) (ha : a ∈ X) :
        ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 1) ≤
        6930 + ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 12) := by
      calc _ ≤ ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (11 + (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 12)) :=
            sum_le_sum (fun g _ => by omega)
        _ = _ := by rw [sum_add_distrib, sum_const, Gv_card X hX ha, smul_eq_mul]
    calc _ ≤ ∑ a ∈ X, (6930 + ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 12)) :=
          sum_le_sum per
      _ = _ := by rw [sum_add_distrib, sum_const, hX, smul_eq_mul]
  have sumT : ∑ a ∈ X, ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun g => 2 ≤ (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ∧ ¬ (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))).card
      ≤ 16 * (((X.powersetCard 4).filter (fun Q₀ => 6 ≤ ((((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).filter (fun x₁ => x₁.1 ∪ x₁.2 = Q₀)).card))).card := by
    refine le_trans (le_of_eq ?_) (tri_bound X c edges)
    rw [card_filter_prod X (X.powersetCard 3)
      (fun a g => a ∈ g ∧ 2 ≤ (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ∧ ¬ (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))]
    apply sum_congr rfl
    intro a _
    rw [filter_filter]
  have total := sum_le_sum vb
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, hX,
    smul_eq_mul, sumE] at total
  have shadow := shadow_budget X D hX dX
  have parts := card_filter_add_card_filter_not (s := X.powersetCard 5) (fun Y => ∃ d∈D, d⊆Y)
  rw [← hEdef, card_powersetCard, hX, show Nat.choose 37 5 = 435897 by decide] at parts
  have low := adj_lower X c
  rw [← hD] at low
  have up := adj_upper X c hX edges
  omega

end OMA.DenseMany



namespace OMA.DenseMany
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α]

theorem fan_degree' {α : Type*} [DecidableEq α] (X : Finset α) (c : Finset α → ℝ)
    (edges : ∀ B⊆X, B.card=2 → ∀ r, ((X\B).filter fun z => c (insert z B)=r).card≤2)
    {a : α} (ha : a ∈ X) (r : ℝ) (b : α) :
    let L := ((X.erase a).powersetCard 2).filter fun B => c (insert a B)=r
    (L.filter (b ∈ ·)).card ≤ 2 := by
  dsimp only
  let L := ((X.erase a).powersetCard 2).filter fun B => c (insert a B)=r
  let U := L.biUnion id
  have support : U ⊆ X.erase a := by
    intro x hx
    obtain ⟨B,hB,mem⟩ := mem_biUnion.mp hx
    exact (mem_powersetCard.mp (mem_filter.mp hB).1).1 mem
  change (L.filter (b ∈ ·)).card ≤ 2
  by_cases inU : b ∈ U
  ·
    have hb : b ∈ X.erase a := support inU
    have ba : b ≠ a := (mem_erase.mp hb).1
    let P : Finset α := {a,b}
    have sz : P.card = 2 := card_pair ba.symm
    have hP : P ⊆ X := insert_subset ha (singleton_subset_iff.mpr (mem_erase.mp hb).2)
    let T := (X\P).filter fun z => c (insert z P) = r
    have sub : L.filter (b ∈ ·) ⊆ T.image (fun z => ({b,z} : Finset α)) := by
      intro B h
      obtain ⟨hB,bB⟩ := mem_filter.mp h
      obtain ⟨hB,col⟩ := mem_filter.mp hB
      obtain ⟨inV,szB⟩ := mem_powersetCard.mp hB
      obtain ⟨z,ne,w,eq⟩ := Finset.card_eq_two.mp szB
      rcases (show b = z ∨ b = ne by simpa [eq] using bB) with e|e
      · subst z
        have hn := mem_erase.mp (inV (show ne∈B by simp [eq]))
        exact mem_image.mpr ⟨ne,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hn.2,by simp [P,hn.1,w.symm]⟩,
          by convert col using 2; ext x; simp [P,eq]; tauto⟩,eq.symm⟩
      · subst ne
        have hn := mem_erase.mp (inV (show z∈B by simp [eq]))
        exact mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hn.2,by simp [P,hn.1,w]⟩,
          by convert col using 2; ext x; simp [P,eq]; tauto⟩,by rw [eq,pair_comm]⟩
    exact (card_le_card sub).trans (card_image_le.trans (edges P hP sz r))
  · have empty : L.filter (b ∈ ·) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro B h
      obtain ⟨hB,hb⟩ := mem_filter.mp h
      exact inU (mem_biUnion.mpr ⟨B,hB,hb⟩)
    simp [empty]



/-- Weighted form of `link_budget`: each triple `T` pairs with at most `w T` others. -/
lemma link_budget_w (S : Finset (Finset α)) (c : Finset α → ℝ) (F : Finset (Finset α))
    (p q : Finset α → Finset α) (w : Finset α → ℕ)
    (pair : ∀ Y∈F, p Y∈S ∧ q Y∈S ∧ p Y ≠ q Y ∧ c (p Y)=c (q Y) ∧ p Y ∪ q Y=Y)
    (cap : ∀ T ∈ S, (S.filter fun U => c U=c T).card ≤ w T+1) : 2*F.card ≤ ∑ T ∈ S, w T := by
  classical
  let R (Y T : Finset α) := T=p Y ∨ T=q Y
  have low (Y) (h : Y∈F) : 2 ≤ (S.filter (R Y)).card := by
    obtain ⟨hp,hq,ne,_,_⟩ := pair Y h
    have eq : S.filter (R Y)={p Y,q Y} := by ext T; simp [R]; aesop
    simp [eq,ne]
  have high (T) (hT : T ∈ S) : (F.filter (fun Y => R Y T)).card ≤ w T := by
    let other (Y : Finset α) := if T=p Y then q Y else p Y
    have info {Y} (h : Y ∈ F.filter (fun Y => R Y T)) :
        other Y ∈ S ∧ other Y ≠ T ∧ c (other Y) = c T ∧ T ∪ other Y=Y := by
      obtain ⟨hY,rel⟩ := mem_filter.mp h
      obtain ⟨hp,hq,ne,col,un⟩ := pair Y hY
      rcases rel with e|e
      · simp only [other,e,ite_true]
        exact ⟨hq,ne.symm,col.symm,un⟩
      · simp only [other,e,if_neg ne.symm]
        exact ⟨hp,ne,col,(union_comm _ _).trans un⟩
    have cmp : (F.filter (fun Y => R Y T)).card ≤ ((S.filter fun U => c U=c T).erase T).card := by
      apply card_le_card_of_injOn other
      · intro Y h
        obtain ⟨hs,hn,hc,_⟩ := info h
        exact mem_erase.mpr ⟨hn,mem_filter.mpr ⟨hs,hc⟩⟩
      · intro Y hY Z hZ eq
        rw [←(info hY).2.2.2,←(info hZ).2.2.2,eq]
    have del := card_erase_add_one (mem_filter.mpr ⟨hT,rfl⟩ : T∈S.filter fun U => c U=c T)
    have lim := cap T hT
    omega
  have two : 2*F.card ≤ ∑ Y ∈ F, (S.filter (R Y)).card := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]; exact sum_le_sum low
  calc 2*F.card ≤ ∑ Y ∈ F, (S.filter (R Y)).card := two
    _ = ∑ T ∈ S, (F.filter (fun Y => R Y T)).card := exchange F S R
    _ ≤ ∑ T ∈ S, w T := sum_le_sum high

/-- A vertex link has at most 36 edges: every point lies on at most two of them. -/
lemma fan_le (X : Finset α) (c : Finset α → ℝ) (hX : X.card=37)
    (edges : ∀ B⊆X, B.card=2 → ∀ r, ((X\B).filter fun z => c (insert z B)=r).card≤2)
    {a : α} (ha : a ∈ X) (r : ℝ) :
    (((X.erase a).powersetCard 2).filter fun B => c (insert a B)=r).card ≤ 36 := by
  classical
  set L := ((X.erase a).powersetCard 2).filter fun B => c (insert a B)=r with hL
  have deg (b : α) : (L.filter (b ∈ ·)).card ≤ 2 := fan_degree' X c edges ha r b
  have ex := exchange (X.erase a) L (fun b B => b ∈ B)
  have each (B) (hB : B ∈ L) : ((X.erase a).filter (· ∈ B)).card = 2 := by
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp (mem_filter.mp hB).1
    rw [← sz]; congr 1; ext x; simp only [mem_filter]; exact ⟨And.right,fun h => ⟨sub h,h⟩⟩
  rw [sum_congr rfl each, sum_const, smul_eq_mul] at ex
  have up : ∑ b ∈ X.erase a, (L.filter (b ∈ ·)).card ≤ ∑ b ∈ X.erase a, 2 := sum_le_sum fun b _ => deg b
  rw [sum_const, smul_eq_mul, card_erase_of_mem ha, hX] at up
  omega


end OMA.DenseMany

namespace OMA.DenseMany
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α]

/-- The dense excess at one vertex is at most `864` per dense radius. -/
lemma ex_vertex_le (X : Finset α) (c : Finset α → ℝ) (hX : X.card = 37)
    (edges : ∀ B⊆X, B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2)
    {a : α} (ha : a ∈ X) (R : Finset ℝ)
    (thin : ∀ r, r ∉ R → (((X.erase a).powersetCard 2).filter fun B => c (insert a B)=r).card ≤ 12) :
    ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 12) ≤ 864 * R.card := by
  have conv : ∀ r, (((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = r) =
      ((X.powersetCard 3).filter ({a} ⊆ ·)).filter (fun T => c T = r) := by
    intro r
    congr 1
    exact filter_congr (fun T _ => singleton_subset_iff.symm)
  have m36 : ∀ r, ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = r)).card ≤ 36 := by
    intro r
    rw [conv]
    exact vertex_fiber X c a r 36 (fan_le X c hX edges ha r)
  have term : ∀ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 12) ≤
      if c g ∈ R then 24 else 0 := by
    intro g _
    split_ifs with h
    · have := m36 (c g); omega
    · have := vertex_fiber X c a (c g) 12 (thin (c g) h)
      rw [← conv] at this
      omega
  refine (sum_le_sum term).trans ?_
  rw [← sum_filter, sum_const, smul_eq_mul]
  have sub : (((X.powersetCard 3).filter (a ∈ ·))).filter (fun g => c g ∈ R) ⊆
      R.biUnion (fun r => (((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = r)) := by
    intro g hg
    obtain ⟨hg, hR⟩ := mem_filter.mp hg
    exact mem_biUnion.mpr ⟨c g, hR, mem_filter.mpr ⟨hg, rfl⟩⟩
  have le : ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun g => c g ∈ R)).card ≤ 36 * R.card := by
    refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
    calc _ ≤ ∑ r ∈ R, 36 := sum_le_sum (fun r _ => m36 r)
      _ = 36 * R.card := by rw [sum_const, smul_eq_mul, mul_comm]
  omega

end OMA.DenseMany

namespace OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3
open Finset EuclideanGeometry Erdos827
open scoped Classical

/-- Dense excess at least `37 * 630` and some vertex with two distinct dense radii.
For a vertex `a` and a radius `r`, let `m` be the number of triangles through `a` of
circumradius `r`; the double sum adds `m - 12` (truncated at zero) once for each of those
`m` triangles, so a dense pair (`m ≥ 13`) contributes `m * (m - 12) ≤ 864`. -/
def H1 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  23310 ≤ ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
    (((X.powersetCard 3).filter (fun U => a ∈ U ∧
      ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12) →
  (∃ a ∈ X, ∃ r s : ℝ, r ≠ s ∧
    13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) r)).card ∧
    13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) s)).card) →
  ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

/-- Dense excess at least `37 * 630` and at most one dense radius at every vertex. Since a
vertex with a single dense radius contributes at most `36 * 24 = 864`, at least 27 distinct
vertices are dense; this consequence is included as a hypothesis (it is proved in `main`). -/
def H2 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  23310 ≤ ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
    (((X.powersetCard 3).filter (fun U => a ∈ U ∧
      ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12) →
  (∀ a ∈ X, ∀ r s : ℝ,
    13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) r)).card →
    13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) s)).card →
    r = s) →
  27 ≤ (X.filter (fun a => ∃ r : ℝ,
    13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) r)).card)).card →
  ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

theorem main : H1 → H2 → OMA.R_Erdos827_erdos_827_variants_n_five_le_R1.H3 := by
  intro two one X size gp a ha r rich
  obtain ⟨c, track, cap⟩ := Erdos827RefinedGeo.radius_coloring X gp
  have same : ∀ T ∈ X.powersetCard 3, ∀ U ∈ X.powersetCard 3,
      ((∃ s, OnCircleOfRadius T s ∧ OnCircleOfRadius U s) ↔ c U = c T) := by
    intro T hT U hU
    obtain ⟨tx, t3⟩ := mem_powersetCard.mp hT
    obtain ⟨ux, u3⟩ := mem_powersetCard.mp hU
    constructor
    · rintro ⟨s, hs, hs'⟩
      exact ((track U ux u3 s).mpr hs').trans ((track T tx t3 s).mpr hs).symm
    · intro e
      exact ⟨c T, (track T tx t3 (c T)).mp rfl, (track U ux u3 (c T)).mp e⟩
  have excess : (∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
      (((X.powersetCard 3).filter (fun U => a ∈ U ∧
        ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)) =
      ∑ a ∈ X, ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)),
        (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 12) := by
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro T hT
    obtain ⟨hT3, -⟩ := mem_filter.mp hT
    congr 2
    ext U
    simp only [mem_filter]
    constructor
    · rintro ⟨hU, bU, h⟩
      exact ⟨⟨hU, bU⟩, (same T hT3 U hU).mp h⟩
    · rintro ⟨⟨hU, bU⟩, h⟩
      exact ⟨hU, bU, (same T hT3 U hU).mpr h⟩
  by_cases big : 23310 ≤ ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
      (((X.powersetCard 3).filter (fun U => a ∈ U ∧
        ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)
  · by_cases h : ∃ a ∈ X, ∃ r s : ℝ, r ≠ s ∧
        13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) r)).card ∧
        13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) s)).card
    · exact two X size gp big h
    · have uniq : ∀ b ∈ X, ∀ r s : ℝ,
          13 ≤ (((X.erase b).powersetCard 2).filter (fun B => OnCircleOfRadius (insert b B) r)).card →
          13 ≤ (((X.erase b).powersetCard 2).filter (fun B => OnCircleOfRadius (insert b B) s)).card →
          r = s := by
        intro b hb r s hr hs
        by_contra ne
        exact h ⟨b, hb, r, s, ne, hr, hs⟩
      refine one X size gp big uniq ?_
      have colors : ∀ v ∈ X, ∀ s : ℝ,
          (((X.erase v).powersetCard 2).filter (fun B => OnCircleOfRadius (insert v B) s)).card =
          (((X.erase v).powersetCard 2).filter (fun B => c (insert v B) = s)).card := by
        intro v hv s
        congr 1
        apply filter_congr
        intro B hB
        obtain ⟨sub, sz⟩ := mem_powersetCard.mp hB
        have an : v ∉ B := fun h => notMem_erase v X (sub h)
        exact (track _ (insert_subset hv (sub.trans (erase_subset ..))) (by simp [an, sz]) s).symm
      have per : ∀ v ∈ X, ∑ g ∈ ((X.powersetCard 3).filter (v ∈ ·)),
          (((((X.powersetCard 3).filter (v ∈ ·))).filter (fun q => c q = c g)).card - 12) ≤
          864 * (if ∃ r : ℝ, 13 ≤ (((X.erase v).powersetCard 2).filter
            (fun B => OnCircleOfRadius (insert v B) r)).card then 1 else 0) := by
        intro v hv
        by_cases hd : ∃ r : ℝ, 13 ≤ (((X.erase v).powersetCard 2).filter
            (fun B => OnCircleOfRadius (insert v B) r)).card
        · rw [if_pos hd]
          obtain ⟨r0, h0⟩ := hd
          have e := OMA.DenseMany.ex_vertex_le X c size cap hv {r0} (fun r hr => by
            have : ¬ 13 ≤ (((X.erase v).powersetCard 2).filter
                (fun B => OnCircleOfRadius (insert v B) r)).card :=
              fun h => hr (mem_singleton.mpr (uniq v hv r r0 h h0))
            rw [← colors v hv r]
            omega)
          rw [card_singleton] at e
          exact e
        · rw [if_neg hd]
          have e := OMA.DenseMany.ex_vertex_le X c size cap hv ∅ (fun r _ => by
            have : ¬ 13 ≤ (((X.erase v).powersetCard 2).filter
                (fun B => OnCircleOfRadius (insert v B) r)).card := fun h => hd ⟨r, h⟩
            rw [← colors v hv r]
            omega)
          rw [card_empty] at e
          exact e
      have tot := sum_le_sum per
      rw [← mul_sum, ← card_filter, ← excess] at tot
      omega
  · rw [excess] at big
    obtain ⟨Y, yx, sy, injective⟩ := OMA.DenseMany.rainbow_refined X c size cap (by omega)
    refine ⟨Y, yx, sy, ?_⟩
    intro T ty U uy st su ne s hr hs
    apply ne
    exact injective (mem_powersetCard.mpr ⟨ty, st⟩) (mem_powersetCard.mpr ⟨uy, su⟩)
      (((track T (Subset.trans ty yx) st s).mpr hr).trans
        ((track U (Subset.trans uy yx) su s).mpr hs).symm)

end OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3


-- ===== proofs/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.lean =====

/-
# Exact Erdős 827 R3.H2: local submission candidate

Independent proof candidate. Compilation status is recorded against the exact
commit in PR16. H2 already has a compositional proof on fork main. The
independent lower bound on dense vertex–radius pairs is the mathematical
interest of this proof.
The original ordinary proof and modular source were independently reviewed.
This diagnostic revises the source in response to the compiler. The SHA256
labels on module boundaries identify inputs to the original assembly.
The original R1 geometry credits @ivillar and @Genbox; the original
R3 counting credits @bnb9001 and its cited predecessors.
Full provenance and SHA256 hashes are in SUBMISSION_MANIFEST.json.
The exact registered target remains the final declaration.
-/

/- Original R1 geometry: byte-exact namespace blocks one and three. -/
namespace Erdos827Fan
open EuclideanGeometry Erdos827 Finset
open scoped Classical

private theorem reflected_dist (p q x : ℝ²) :
    dist (p + q - x) p = dist x q := by
  rw [dist_comm x q, dist_eq_norm, dist_eq_norm]
  congr 1
  abel

/-- Two distinct intersections of two distinct circles of the same radius are
interchanged by the central reflection that interchanges the centers. -/
theorem chord_sum {a b p q : ℝ²} {r : ℝ} (hab : a ≠ b) (hpq : p ≠ q)
    (hap : dist a p = r) (haq : dist a q = r)
    (hbp : dist b p = r) (hbq : dist b q = r) : a + b = p + q := by
  have swap (x : ℝ²) (hx : dist x p = r) (hy : dist x q = r) :
      p + q - x = a ∨ p + q - x = b := by
    apply eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hpq hab hap hbp
      ((reflected_dist p q x).trans hy) haq hbq
    rw [add_comm p q, reflected_dist, hx]
  rcases swap a hap haq with h | h
  · rcases swap b hbp hbq with k | k
    · exact (hab (by rw [← sub_right_inj (a := p+q)]; exact h.trans k.symm)).elim
    · exfalso
      apply hab
      ext i
      have H := congrArg (fun z : ℝ² => z i) h
      have K := congrArg (fun z : ℝ² => z i) k
      change p i + q i - a i = a i at H
      change p i + q i - b i = b i at K
      linarith
  · rw [sub_eq_iff_eq_add] at h
    rw [h, add_comm]

/-- A center and the vertex not on its chord determine the only candidate for the
fourth vertex when three faces have the given radius. -/
theorem third_face_forces_fourth {a b c d o p q : ℝ²} {r : ℝ}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hop : o ≠ p) (hoq : o ≠ q) (hpq : p ≠ q)
    (ao : dist a o = r) (bo : dist b o = r) (co : dist c o = r)
    (ap : dist a p = r) (bp : dist b p = r) (dp : dist d p = r)
    (aq : dist a q = r) (cq : dist c q = r) (dq : dist d q = r) :
    d = a + b + c - (o + o) ∧ OnCircleOfRadius {b,c,d} r := by
  have ab := chord_sum hab hop ao ap bo bp
  have ac := chord_sum hac hoq ao aq co cq
  have ad := chord_sum had hpq ap aq dp dq
  have P : p = a+b-o := by rw [ab]; abel
  have Q : q = a+c-o := by rw [ac]; abel
  have D : d = a+b+c-(o+o) := by
    calc d = (a+d)-a := by abel
         _ = _ := by rw [ad,P,Q]; abel
  refine ⟨D, b+c-o, ?_⟩
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with hx | hx | hx <;> subst x
  · rw [dist_comm, reflected_dist, dist_comm, co]
  · rw [dist_comm, add_comm b c, reflected_dist, dist_comm, bo]
  · rw [D, dist_eq_norm]
    convert ao using 1
    rw [dist_eq_norm]; congr 1; abel

end Erdos827Fan

namespace Erdos827Fan
open EuclideanGeometry Erdos827 Finset
open scoped Classical

private theorem intersecting_triple {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    (sz : ∀ e ∈ F, e.card = 2) (deg : ∀ x, (F.filter (x ∈ ·)).card ≤ 2)
    {e f g : Finset α} (he : e ∈ F) (hf : f ∈ F) (hg : g ∈ F)
    (ef : e ≠ f) (eg : e ≠ g) (fg : f ≠ g)
    (i : ¬ Disjoint e f) (j : ¬ Disjoint e g) (k : ¬ Disjoint f g) :
    ∃ x y z : α, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ {x,y} ∈ F ∧ {x,z} ∈ F ∧ {y,z} ∈ F := by
  obtain ⟨x,xe,xf⟩ := Finset.not_disjoint_iff.mp i
  obtain ⟨y,ye,yg⟩ := Finset.not_disjoint_iff.mp j
  obtain ⟨z,zf,zg⟩ := Finset.not_disjoint_iff.mp k
  have no (t : α) (te : t ∈ e) (tf : t ∈ f) (tg : t ∈ g) : False := by
    have h : 2 < (F.filter (t ∈ ·)).card := Finset.two_lt_card_iff.mpr
      ⟨e,f,g,mem_filter.mpr ⟨he,te⟩,mem_filter.mpr ⟨hf,tf⟩,mem_filter.mpr ⟨hg,tg⟩,ef,eg,fg⟩
    exact (Nat.not_lt_of_ge (deg t)) h
  have xy : x ≠ y := fun h => no y ye (h ▸ xf) yg
  have xz : x ≠ z := fun h => no z (h ▸ xe) zf zg
  have yz : y ≠ z := fun h => no z (h ▸ ye) zf zg
  have identify {u v : α} {E : Finset α} (ne : u ≠ v) (uE : u ∈ E) (vE : v ∈ E)
      (hE : E ∈ F) : ({u,v} : Finset α) ∈ F := by
    have eq : ({u,v} : Finset α) = E := eq_of_subset_of_card_le
      (insert_subset uE (singleton_subset_iff.mpr vE)) (by rw [card_pair ne, sz E hE])
    exact eq.symm ▸ hE
  exact ⟨x,y,z,xy,xz,yz,identify xy xe ye he,identify xz xf zf hf,identify yz yg zg hg⟩

private theorem four_not_on_one {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {a b c d : ℝ²} (m : ({a,b,c,d} : Finset ℝ²) ⊆ X)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (o : ℝ²) (r : ℝ) (ao : dist a o = r) (bo : dist b o = r)
    (co : dist c o = r) (do' : dist d o = r) : False := by
  apply gp.2 (({a,b,c,d} : Finset ℝ²) : Set ℝ²) m
  · simp [ab,ac,ad,bc,bd,cd]
  · refine ⟨o,r,?_⟩
    intro x hx
    simp only [mem_coe, mem_insert, mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> assumption

/-- A triangle in the link completes to four equal-radius faces. -/
theorem complete_block {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {a b c d : ℝ²} (m : ({a,b,c,d} : Finset ℝ²) ⊆ X)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    {r : ℝ} (abc : OnCircleOfRadius {a,b,c} r)
    (abd : OnCircleOfRadius {a,b,d} r) (acd : OnCircleOfRadius {a,c,d} r) :
    OnCircleOfRadius {b,c,d} r := by
  obtain ⟨o,ho⟩ := abc
  obtain ⟨p,hp⟩ := abd
  obtain ⟨q,hq⟩ := acd
  have ao := ho a (by simp); have bo := ho b (by simp); have co := ho c (by simp)
  have ap := hp a (by simp); have bp := hp b (by simp); have dp := hp d (by simp)
  have aq := hq a (by simp); have cq := hq c (by simp); have dq := hq d (by simp)
  have distinct := four_not_on_one gp m ab ac ad bc bd cd
  have op : o ≠ p := fun h => distinct o r ao bo co (h ▸ dp)
  have oq : o ≠ q := fun h => distinct o r ao bo co (h ▸ dq)
  have pq : p ≠ q := fun h => distinct p r ap bp (h ▸ cq) dp
  exact (third_face_forces_fourth ab ac ad op oq pq ao bo co ap bp dp aq cq dq).2

end Erdos827Fan

/- Proved alias to the original R3 radius-coloring theorem. -/
/-
Local single-file assembly bridge; UNCOMPILED. The R3 radius-coloring theorem
has the same exact geometric statement as the R1 theorem used by the frozen
four-cycle module. This proved alias avoids a second reduction import in the
official checker format. It changes none of the frozen module sources.
-/
namespace Erdos827Fan
open EuclideanGeometry Erdos827 Finset
open scoped Classical

theorem radius_coloring : ∀ X : Finset ℝ², InGeneralPosition (X : Set ℝ²) →
    ∃ c : Finset ℝ² → ℝ,
      (∀ T ⊆ X, T.card = 3 → ∀ r, c T = r ↔ OnCircleOfRadius T r) ∧
      ∀ B ⊆ X, B.card = 2 → ∀ r,
        ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2 := by
  intro X gp
  exact Erdos827RefinedGeo.radius_coloring X gp

end Erdos827Fan

/- BEGIN frozen module FiniteGraphSlack; SHA256 2482d38210eb38743e08f3d84bb29a2767e825209529ba8f26decccaf8a3a3fc -/
/-
# Component-free exact slack for finite graphs of maximum degree two

Complete local proof source; UNCOMPILED. No Lean runtime is available here.
Every count below is a finite set cardinality. The proof counts actual ordered
length-two paths twice, then uses the four possible vertex degree classes.
It assumes no component classification, incidence identity, or slack budget.
-/
namespace W08GraphSlack
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α]

noncomputable def neighbors (V : Finset α) (R : α → α → Prop) (v : α) : Finset α :=
  V.filter (R v)

def IsOpenMiddle (V : Finset α) (R : α → α → Prop) (v : α) : Prop :=
  ∃ u ∈ neighbors V R v, ∃ w ∈ neighbors V R v, u ≠ w ∧ ¬ R u w

noncomputable def middleVertices (V : Finset α) (R : α → α → Prop) : Finset α :=
  V.filter (IsOpenMiddle V R)

noncomputable def isolatedVertices (V : Finset α) (R : α → α → Prop) : Finset α :=
  V.filter (fun v => (neighbors V R v).card = 0)

noncomputable def degreeOneVertices (V : Finset α) (R : α → α → Prop) : Finset α :=
  V.filter (fun v => (neighbors V R v).card = 1)

/-- Under degree at most two, these are exactly the vertices with two
adjacent neighbors. The predicate matches the original source flag guard. -/
noncomputable def triangleVertices (V : Finset α) (R : α → α → Prop) : Finset α :=
  V.filter (fun v => 2 ≤ (neighbors V R v).card ∧ ¬ IsOpenMiddle V R v)

noncomputable def commonNeighbors (V : Finset α) (R : α → α → Prop)
    (u w : α) : Finset α :=
  V.filter (fun v => R u v ∧ R w v)

def TwoStep (V : Finset α) (R : α → α → Prop) (u w : α) : Prop :=
  u ≠ w ∧ ¬ R u w ∧ ∃ v ∈ V, R u v ∧ R w v

noncomputable def twoStepRow (V : Finset α) (R : α → α → Prop) (u : α) :
    Finset α :=
  V.filter (TwoStep V R u)

noncomputable def twoStepPairs (V : Finset α) (R : α → α → Prop) : Finset (α × α) :=
  (V ×ˢ V).filter (fun uw => TwoStep V R uw.1 uw.2)

/-- Ordered nonadjacent endpoint pairs with exactly two common neighbors. -/
noncomputable def doubleCommonPairs (V : Finset α) (R : α → α → Prop) :
    Finset (α × α) :=
  (twoStepPairs V R).filter (fun uw => (commonNeighbors V R uw.1 uw.2).card = 2)

noncomputable def neighborPairs (V : Finset α) (R : α → α → Prop) (v : α) :
    Finset (α × α) :=
  (neighbors V R v ×ˢ neighbors V R v).filter (fun uw => uw.1 ≠ uw.2 ∧ ¬ R uw.1 uw.2)

/-- The first coordinate is the middle; the last two are ordered endpoints. -/
noncomputable def orderedLengthTwoPaths (V : Finset α) (R : α → α → Prop) :
    Finset (α × (α × α)) :=
  (V ×ˢ (V ×ˢ V)).filter (fun z =>
    R z.1 z.2.1 ∧ R z.1 z.2.2 ∧ z.2.1 ≠ z.2.2 ∧ ¬ R z.2.1 z.2.2)

noncomputable def degreeMass (V : Finset α) (R : α → α → Prop) : ℕ :=
  ∑ v ∈ V, (neighbors V R v).card

noncomputable def phi (V : Finset α) (R : α → α → Prop) : ℕ :=
  (twoStepPairs V R).card - (middleVertices V R).card + (isolatedVertices V R).card

private lemma card_filter_product {β γ : Type*} (S : Finset β) (T : Finset γ)
    (P : β → γ → Prop) [∀ u v, Decidable (P u v)] :
    ((S ×ˢ T).filter (fun z => P z.1 z.2)).card =
      ∑ u ∈ S, (T.filter (P u)).card := by
  rw [card_filter, sum_product]
  simp only [card_filter]

private lemma exchange {β γ : Type*} (S : Finset β) (T : Finset γ)
    (P : β → γ → Prop) [∀ u v, Decidable (P u v)] :
    (∑ u ∈ S, (T.filter (P u)).card) =
      ∑ v ∈ T, (S.filter (fun u => P u v)).card := by
  simp only [card_filter]
  exact sum_comm

private lemma indicator_sum {β : Type*} [DecidableEq β]
    (S T : Finset β) (hT : T ⊆ S) :
    (∑ x ∈ S, if x ∈ T then 1 else 0) = T.card := by
  have hfilter : S.filter (fun x => x ∈ T) = T := by
    ext x
    simp only [mem_filter]
    exact ⟨And.right, fun hx => ⟨hT hx, hx⟩⟩
  rw [← card_filter, hfilter]

lemma common_pos_iff (V : Finset α) (R : α → α → Prop) (u w : α) :
    0 < (commonNeighbors V R u w).card ↔ ∃ v ∈ V, R u v ∧ R w v := by
  simp only [commonNeighbors, card_pos, filter_nonempty_iff]

lemma common_card_le (V : Finset α) (R : α → α → Prop) (u w : α) :
    (commonNeighbors V R u w).card ≤ (neighbors V R u).card := by
  apply card_le_card
  intro v hv
  obtain ⟨hvV, huv, _⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨hvV, huv⟩

lemma middle_degree_two (V : Finset α) (R : α → α → Prop) (v : α)
    (cap : (neighbors V R v).card ≤ 2) (h : IsOpenMiddle V R v) :
    (neighbors V R v).card = 2 := by
  obtain ⟨u, hu, w, hw, ne, _⟩ := h
  have sub : ({u, w} : Finset α) ⊆ neighbors V R v := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact hu
    · rw [mem_singleton.mp hx]
      exact hw
  have low := card_le_card sub
  rw [card_pair ne] at low
  omega

lemma neighborPairs_card (V : Finset α) (R : α → α → Prop)
    (symm : (∀ ⦃u v⦄, R u v → R v u)) (v : α) (cap : (neighbors V R v).card ≤ 2) :
    (neighborPairs V R v).card = if IsOpenMiddle V R v then 2 else 0 := by
  by_cases hm : IsOpenMiddle V R v
  · rw [if_pos hm]
    obtain ⟨u, hu, w, hw, ne, nonadj⟩ := hm
    have sub : ({u, w} : Finset α) ⊆ neighbors V R v := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact hu
      · rw [mem_singleton.mp hx]
        exact hw
    have hN : neighbors V R v = {u, w} :=
      (eq_of_subset_of_card_le sub (by rw [card_pair ne]; exact cap)).symm
    have reverse_nonadj : ¬ R w u := fun h => nonadj (symm h)
    have hpairs : neighborPairs V R v = {(u, w), (w, u)} := by
      ext z
      rcases z with ⟨x, y⟩
      simp only [neighborPairs, hN, mem_filter, mem_product, mem_insert,
        mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hx, hy⟩, hxy, _⟩
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact False.elim (hxy rfl)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact False.elim (hxy rfl)
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨Or.inl rfl, Or.inr rfl⟩, ne, nonadj⟩
        · exact ⟨⟨Or.inr rfl, Or.inl rfl⟩, ne.symm, reverse_nonadj⟩
    have pair_ne : (u, w) ≠ (w, u) := fun h => ne (congrArg Prod.fst h)
    rw [hpairs, card_pair pair_ne]
  · rw [if_neg hm]
    have empty : neighborPairs V R v = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro uw huw hp
      exact hm ⟨uw.1, (mem_product.mp huw).1, uw.2, (mem_product.mp huw).2, hp⟩
    rw [empty, card_empty]

private lemma ordered_paths_by_first (V : Finset α) (R : α → α → Prop) :
    (orderedLengthTwoPaths V R).card =
      ∑ v ∈ V, ((V ×ˢ V).filter (fun uw =>
        R v uw.1 ∧ R v uw.2 ∧ uw.1 ≠ uw.2 ∧ ¬ R uw.1 uw.2)).card := by
  unfold orderedLengthTwoPaths
  simp only [card_filter, sum_product]

private lemma ordered_paths_by_pair (V : Finset α) (R : α → α → Prop) :
    (orderedLengthTwoPaths V R).card =
      ∑ uw ∈ V ×ˢ V, (V.filter (fun v =>
        R v uw.1 ∧ R v uw.2 ∧ uw.1 ≠ uw.2 ∧ ¬ R uw.1 uw.2)).card := by
  rw [ordered_paths_by_first]
  simp only [card_filter]
  exact sum_comm

theorem paths_by_middle (V : Finset α) (R : α → α → Prop)
    (symm : (∀ ⦃u v⦄, R u v → R v u)) (cap : ∀ v ∈ V, (neighbors V R v).card ≤ 2) :
    (orderedLengthTwoPaths V R).card = 2 * (middleVertices V R).card := by
  rw [ordered_paths_by_first]
  calc
    _ = ∑ v ∈ V, (neighborPairs V R v).card := by
      apply sum_congr rfl
      intro v _
      congr 1
      ext uw
      simp only [neighborPairs, neighbors, mem_filter, mem_product]
      tauto
    _ = ∑ v ∈ V, (if IsOpenMiddle V R v then 2 else 0) := by
      apply sum_congr rfl
      intro v hv
      exact neighborPairs_card V R symm v (cap v hv)
    _ = 2 * (middleVertices V R).card := by
      unfold middleVertices
      rw [card_filter, mul_sum]
      apply sum_congr rfl
      intro v _
      split_ifs <;> simp

theorem paths_by_endpoints (V : Finset α) (R : α → α → Prop)
    (symm : (∀ ⦃u v⦄, R u v → R v u)) (cap : ∀ v ∈ V, (neighbors V R v).card ≤ 2) :
    (orderedLengthTwoPaths V R).card =
      (twoStepPairs V R).card + (doubleCommonPairs V R).card := by
  have per (uw : α × α) (huw : uw ∈ V ×ˢ V) :
      (V.filter (fun v =>
        R v uw.1 ∧ R v uw.2 ∧ uw.1 ≠ uw.2 ∧ ¬ R uw.1 uw.2)).card =
      (if uw ∈ twoStepPairs V R then 1 else 0) +
        (if uw ∈ doubleCommonPairs V R then 1 else 0) := by
    have hk : (commonNeighbors V R uw.1 uw.2).card ≤ 2 :=
      (common_card_le V R uw.1 uw.2).trans (cap uw.1 (mem_product.mp huw).1)
    by_cases guard : uw.1 ≠ uw.2 ∧ ¬ R uw.1 uw.2
    · have hfilter : V.filter (fun v =>
          R v uw.1 ∧ R v uw.2 ∧ uw.1 ≠ uw.2 ∧ ¬ R uw.1 uw.2) =
          commonNeighbors V R uw.1 uw.2 := by
        ext v
        simp only [mem_filter, commonNeighbors]
        constructor
        · rintro ⟨hv, hvu, hvw, _, _⟩
          exact ⟨hv, symm hvu, symm hvw⟩
        · rintro ⟨hv, huv, hwv⟩
          exact ⟨hv, symm huv, symm hwv, guard.1, guard.2⟩
      rw [hfilter]
      have hw : uw ∈ twoStepPairs V R ↔ 0 < (commonNeighbors V R uw.1 uw.2).card := by
        have hm : uw ∈ twoStepPairs V R ↔
            uw ∈ V ×ˢ V ∧ TwoStep V R uw.1 uw.2 := mem_filter
        rw [hm]
        constructor
        · intro h
          exact (common_pos_iff V R uw.1 uw.2).mpr h.2.2.2
        · intro h
          exact ⟨huw, guard.1, guard.2, (common_pos_iff V R uw.1 uw.2).mp h⟩
      have hb : uw ∈ doubleCommonPairs V R ↔
          (commonNeighbors V R uw.1 uw.2).card = 2 := by
        simp only [doubleCommonPairs, mem_filter, hw]
        exact ⟨And.right, fun h => ⟨by omega, h⟩⟩
      have cases : (commonNeighbors V R uw.1 uw.2).card = 0 ∨
          (commonNeighbors V R uw.1 uw.2).card = 1 ∨
          (commonNeighbors V R uw.1 uw.2).card = 2 := by omega
      rcases cases with h | h | h <;> simp [hw, hb, h]
    · have empty : V.filter (fun v =>
          R v uw.1 ∧ R v uw.2 ∧ uw.1 ≠ uw.2 ∧ ¬ R uw.1 uw.2) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro v _ hv
        exact guard ⟨hv.2.2.1, hv.2.2.2⟩
      have hw : uw ∉ twoStepPairs V R := by
        intro h
        have h' := (mem_filter.mp h).2
        exact guard ⟨h'.1, h'.2.1⟩
      have hb : uw ∉ doubleCommonPairs V R := fun h => hw (mem_filter.mp h).1
      rw [empty, card_empty, if_neg hw, if_neg hb]
  rw [ordered_paths_by_pair]
  calc
    _ = ∑ uw ∈ V ×ˢ V, ((if uw ∈ twoStepPairs V R then 1 else 0) +
        (if uw ∈ doubleCommonPairs V R then 1 else 0)) := sum_congr rfl per
    _ = (twoStepPairs V R).card + (doubleCommonPairs V R).card := by
      rw [sum_add_distrib,
        indicator_sum (V ×ˢ V) (twoStepPairs V R) (filter_subset _ _),
        indicator_sum (V ×ˢ V) (doubleCommonPairs V R)
          ((filter_subset _ _).trans (filter_subset _ _))]

/-- Count actual ordered length-two paths by middles and by endpoints. -/
theorem incidence_identity (V : Finset α) (R : α → α → Prop)
    (symm : (∀ ⦃u v⦄, R u v → R v u)) (cap : ∀ v ∈ V, (neighbors V R v).card ≤ 2) :
    2 * (middleVertices V R).card =
      (twoStepPairs V R).card + (doubleCommonPairs V R).card := by
  exact (paths_by_middle V R symm cap).symm.trans (paths_by_endpoints V R symm cap)

theorem middle_le_pairs (V : Finset α) (R : α → α → Prop)
    (symm : (∀ ⦃u v⦄, R u v → R v u)) (cap : ∀ v ∈ V, (neighbors V R v).card ≤ 2) :
    (middleVertices V R).card ≤ (twoStepPairs V R).card := by
  have count := incidence_identity V R symm cap
  have sub : (doubleCommonPairs V R).card ≤ (twoStepPairs V R).card :=
    card_le_card (filter_subset _ _)
  omega

private lemma vertex_flags (V : Finset α) (R : α → α → Prop) (v : α)
    (cap : (neighbors V R v).card ≤ 2) :
    (if (neighbors V R v).card = 0 then 1 else 0) +
        (if (neighbors V R v).card = 1 then 1 else 0) +
        (if IsOpenMiddle V R v then 1 else 0) +
        (if 2 ≤ (neighbors V R v).card ∧ ¬ IsOpenMiddle V R v then 1 else 0) = 1 ∧
    (neighbors V R v).card + (if (neighbors V R v).card = 0 then 1 else 0) =
      1 + (if IsOpenMiddle V R v then 1 else 0) +
        (if 2 ≤ (neighbors V R v).card ∧ ¬ IsOpenMiddle V R v then 1 else 0) := by
  by_cases hm : IsOpenMiddle V R v
  · have hd := middle_degree_two V R v cap hm
    simp [hd, hm]
  · have cases : (neighbors V R v).card = 0 ∨ (neighbors V R v).card = 1 ∨
        (neighbors V R v).card = 2 := by omega
    rcases cases with h | h | h <;> simp [h, hm]

theorem vertex_partition (V : Finset α) (R : α → α → Prop)
    (cap : ∀ v ∈ V, (neighbors V R v).card ≤ 2) :
    (isolatedVertices V R).card + (degreeOneVertices V R).card +
        (middleVertices V R).card + (triangleVertices V R).card = V.card := by
  have h := sum_congr rfl (fun v hv => (vertex_flags V R v (cap v hv)).1)
  simpa only [isolatedVertices, degreeOneVertices, middleVertices, triangleVertices,
    card_filter, sum_add_distrib, sum_const, smul_eq_mul, mul_one] using h

theorem degree_identity (V : Finset α) (R : α → α → Prop)
    (cap : ∀ v ∈ V, (neighbors V R v).card ≤ 2) :
    degreeMass V R + (isolatedVertices V R).card =
      V.card + (middleVertices V R).card + (triangleVertices V R).card := by
  have h := sum_congr rfl (fun v hv => (vertex_flags V R v (cap v hv)).2)
  simpa only [degreeMass, isolatedVertices, middleVertices, triangleVertices,
    card_filter, sum_add_distrib, sum_const, smul_eq_mul, mul_one] using h

theorem phi_add_middle (V : Finset α) (R : α → α → Prop)
    (symm : (∀ ⦃u v⦄, R u v → R v u)) (cap : ∀ v ∈ V, (neighbors V R v).card ≤ 2) :
    phi V R + (middleVertices V R).card =
      (twoStepPairs V R).card + (isolatedVertices V R).card := by
  have h := middle_le_pairs V R symm cap
  unfold phi
  omega

/-- The requested exact component-free slack identity. -/
theorem phi_partition (V : Finset α) (R : α → α → Prop)
    (symm : (∀ ⦃u v⦄, R u v → R v u)) (cap : ∀ v ∈ V, (neighbors V R v).card ≤ 2) :
    phi V R + (degreeOneVertices V R).card + (triangleVertices V R).card +
      (doubleCommonPairs V R).card = V.card := by
  have paths := incidence_identity V R symm cap
  have vertices := vertex_partition V R cap
  have slack := phi_add_middle V R symm cap
  omega

/-- This form substitutes directly into the original source's partner bound. -/
theorem degreeMass_add_phi (V : Finset α) (R : α → α → Prop)
    (symm : (∀ ⦃u v⦄, R u v → R v u)) (cap : ∀ v ∈ V, (neighbors V R v).card ≤ 2) :
    degreeMass V R + phi V R =
      V.card + (triangleVertices V R).card + (twoStepPairs V R).card := by
  have degree := degree_identity V R cap
  have slack := phi_add_middle V R symm cap
  omega

omit [DecidableEq α] in
theorem twoStepPairs_card_eq_sum_rows (V : Finset α) (R : α → α → Prop) :
    (twoStepPairs V R).card = ∑ u ∈ V, (twoStepRow V R u).card := by
  exact card_filter_product V V (TwoStep V R)

/-- An actual double-common-neighbor pair determines an induced four-cycle.
The cyclic order is u,v,w,z; all six inequalities and both missing diagonals
are supplied explicitly for the geometric triangle-labeling application. -/
theorem doubleCommonPairs_cycle (V : Finset α) (R : α → α → Prop)
    (symm : (∀ ⦃u v⦄, R u v → R v u)) (irr : (∀ u, ¬ R u u))
    (cap : ∀ v ∈ V, (neighbors V R v).card ≤ 2)
    {u w : α} (huw : (u, w) ∈ doubleCommonPairs V R) :
    ∃ v ∈ V, ∃ z ∈ V,
      u ∈ V ∧ w ∈ V ∧
      u ≠ w ∧ u ≠ v ∧ u ≠ z ∧ w ≠ v ∧ w ≠ z ∧ v ≠ z ∧
      R u v ∧ R v w ∧ R w z ∧ R z u ∧ ¬ R u w ∧ ¬ R v z := by
  obtain ⟨hpair, htwo⟩ := mem_filter.mp huw
  obtain ⟨hprod, ne_uw, nonadj_uw, _⟩ := mem_filter.mp hpair
  obtain ⟨huV, hwV⟩ := mem_product.mp hprod
  obtain ⟨v, z, ne_vz, hset⟩ := card_eq_two.mp htwo
  have hv : v ∈ commonNeighbors V R u w := by rw [hset]; simp
  have hz : z ∈ commonNeighbors V R u w := by rw [hset]; simp
  obtain ⟨hvV, huv, hwv⟩ := mem_filter.mp hv
  obtain ⟨hzV, huz, hwz⟩ := mem_filter.mp hz
  have ne_uv : u ≠ v := by rintro rfl; exact irr _ huv
  have ne_uz : u ≠ z := by rintro rfl; exact irr _ huz
  have ne_wv : w ≠ v := by rintro rfl; exact irr _ hwv
  have ne_wz : w ≠ z := by rintro rfl; exact irr _ hwz
  have sub : ({u, w} : Finset α) ⊆ neighbors V R v := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_filter.mpr ⟨huV, symm huv⟩
    · rw [mem_singleton.mp hx]
      exact mem_filter.mpr ⟨hwV, symm hwv⟩
  have hNv : neighbors V R v = {u, w} :=
    (eq_of_subset_of_card_le sub (by rw [card_pair ne_uw]; exact cap v hvV)).symm
  have nonadj_vz : ¬ R v z := by
    intro hvz
    have hzN : z ∈ neighbors V R v := mem_filter.mpr ⟨hzV, hvz⟩
    rw [hNv] at hzN
    rcases mem_insert.mp hzN with hzu | hzw
    · exact ne_uz hzu.symm
    · exact ne_wz (mem_singleton.mp hzw).symm
  exact ⟨v, hvV, z, hzV, huV, hwV,
    ne_uw, ne_uv, ne_uz, ne_wv, ne_wz, ne_vz,
    huv, symm hwv, hwz, symm huz, nonadj_uw, nonadj_vz⟩

/-- All graph assumptions requested by the application, with actual counts.
Irreflexivity makes the relation a simple graph; the incidence proof itself
uses only symmetry and the degree cap. -/
theorem simple_graph_slack (V : Finset α) (R : α → α → Prop)
    (symm : (∀ ⦃u v⦄, R u v → R v u)) (_irr : (∀ u, ¬ R u u))
    (cap : ∀ v ∈ V, (neighbors V R v).card ≤ 2) :
    2 * (middleVertices V R).card =
      (twoStepPairs V R).card + (doubleCommonPairs V R).card ∧
    (doubleCommonPairs V R).card ≤ (twoStepPairs V R).card ∧
    (middleVertices V R).card ≤ (twoStepPairs V R).card ∧
    0 ≤ phi V R ∧
    phi V R + (degreeOneVertices V R).card + (triangleVertices V R).card +
      (doubleCommonPairs V R).card = V.card := by
  exact ⟨incidence_identity V R symm cap, card_le_card (filter_subset _ _),
    middle_le_pairs V R symm cap, Nat.zero_le _, phi_partition V R symm cap⟩

end W08GraphSlack
/- END frozen module FiniteGraphSlack -/

/- BEGIN frozen module TriBound12; SHA256 e3a1e7000ef32744d8e21c668dec87a91c043a199d2f9acfee77b20d0b5e1f7f -/
/-
Local mathematical continuation for w08.  Complete source; UNCOMPILED.
The import is the unmodified fork reduction with blob
c4bc6066d8748f3c38ba0e280c4bd90fac92d7f3.

This preserves every original hypothesis and the original flag predicate.
Only the concluding constant improves from 16 to 12.
The original tri_bound proof is credited to @bnb9001; inherited fixed-chord
and counting inputs retain the credits in the imported source.
-/
namespace OMA.DenseMany
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α]

/-- Count incident vertex/subset flags by their subset.  This includes the
empty and oversized-subset cases, with no cardinality assumptions on `Q`. -/
lemma incident_flags_card (Q : Finset α) (k : ℕ) :
    ((Q ×ˢ Q.powersetCard k).filter (fun z => z.1 ∈ z.2)).card =
      k * Q.card.choose k := by
  classical
  calc
    _ = ∑ a ∈ Q, ((Q.powersetCard k).filter (fun T => a ∈ T)).card :=
      card_filter_prod Q (Q.powersetCard k) (fun a T => a ∈ T)
    _ = ∑ T ∈ Q.powersetCard k, (Q.filter (fun a => a ∈ T)).card :=
      exchange Q (Q.powersetCard k) (fun a T => a ∈ T)
    _ = ∑ _T ∈ Q.powersetCard k, k := by
      apply sum_congr rfl
      intro T hT
      obtain ⟨hTQ, hTk⟩ := mem_powersetCard.mp hT
      have hfilter : Q.filter (fun a => a ∈ T) = T := by
        ext a
        simp only [mem_filter]
        exact ⟨And.right, fun ha => ⟨hTQ ha, ha⟩⟩
      rw [hfilter, hTk]
    _ = k * Q.card.choose k := by
      rw [sum_const, smul_eq_mul, card_powersetCard, mul_comm]

lemma tri_bound12 (X : Finset α) (c : Finset α → ℝ)
    (edges : ∀ B⊆X, B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2) :
    ((X ×ˢ X.powersetCard 3).filter (fun x => x.1 ∈ x.2 ∧ 2 ≤ (((((X.powersetCard 3).filter (x.1 ∈ ·))).filter (fun w₀ => (x.1 ∈ x.2 ∧ x.1 ∈ w₀ ∧ x.2 ≠ w₀ ∧ c x.2 = c w₀ ∧ (x.2 ∩ w₀).card = 2)))).card ∧
      ¬ (∃ w₁ ∈ ((((X.powersetCard 3).filter (x.1 ∈ ·))).filter (fun w₀ => (x.1 ∈ x.2 ∧ x.1 ∈ w₀ ∧ x.2 ≠ w₀ ∧ c x.2 = c w₀ ∧ (x.2 ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (x.1 ∈ ·))).filter (fun w₀ => (x.1 ∈ x.2 ∧ x.1 ∈ w₀ ∧ x.2 ≠ w₀ ∧ c x.2 = c w₀ ∧ (x.2 ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))).card ≤ 12 * (((X.powersetCard 4).filter (fun Q₀ => 6 ≤ ((((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).filter (fun x₁ => x₁.1 ∪ x₁.2 = Q₀)).card))).card := by
  have sub : (X ×ˢ X.powersetCard 3).filter (fun x => x.1 ∈ x.2 ∧ 2 ≤ (((((X.powersetCard 3).filter (x.1 ∈ ·))).filter (fun w₀ => (x.1 ∈ x.2 ∧ x.1 ∈ w₀ ∧ x.2 ≠ w₀ ∧ c x.2 = c w₀ ∧ (x.2 ∩ w₀).card = 2)))).card ∧
      ¬ (∃ w₁ ∈ ((((X.powersetCard 3).filter (x.1 ∈ ·))).filter (fun w₀ => (x.1 ∈ x.2 ∧ x.1 ∈ w₀ ∧ x.2 ≠ w₀ ∧ c x.2 = c w₀ ∧ (x.2 ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (x.1 ∈ ·))).filter (fun w₀ => (x.1 ∈ x.2 ∧ x.1 ∈ w₀ ∧ x.2 ≠ w₀ ∧ c x.2 = c w₀ ∧ (x.2 ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)) ⊆ (((X.powersetCard 4).filter (fun Q₀ => 6 ≤ ((((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).filter (fun x₁ => x₁.1 ∪ x₁.2 = Q₀)).card))).biUnion (fun Q => (Q ×ˢ Q.powersetCard 3).filter (fun z => z.1 ∈ z.2)) := by
    intro x hx
    obtain ⟨hx, ag, two, ng⟩ := mem_filter.mp hx
    obtain ⟨-, hg⟩ := mem_product.mp hx
    obtain ⟨gx, g3⟩ := mem_powersetCard.mp hg
    obtain ⟨p, hp, q, hq, pq⟩ := one_lt_card.mp (show 1 < (((((X.powersetCard 3).filter (x.1 ∈ ·))).filter (fun w₀ => (x.1 ∈ x.2 ∧ x.1 ∈ w₀ ∧ x.2 ≠ w₀ ∧ c x.2 = c w₀ ∧ (x.2 ∩ w₀).card = 2)))).card by omega)
    have pqi : (p ∩ q).card = 2 := by
      by_contra h; exact ng ⟨p, hp, q, hq, pq, h⟩
    obtain ⟨hpG, adp⟩ := mem_filter.mp hp
    obtain ⟨hqG, adq⟩ := mem_filter.mp hq
    obtain ⟨hp3, -⟩ := mem_filter.mp hpG
    obtain ⟨hq3, -⟩ := mem_filter.mp hqG
    obtain ⟨px, p3⟩ := mem_powersetCard.mp hp3
    obtain ⟨qx, q3⟩ := mem_powersetCard.mp hq3
    obtain ⟨-, -, gp, cgp, igp⟩ := adp
    obtain ⟨-, -, gq, cgq, igq⟩ := adq
    -- q lies in g ∪ p
    have qsub : q ⊆ x.2 ∪ p := by
      by_contra hn
      have lt : (q ∩ (x.2 ∪ p)).card < 3 := by
        by_contra h
        have e := eq_of_subset_of_card_le (inter_subset_left : q ∩ (x.2 ∪ p) ⊆ q)
          (by omega : q.card ≤ (q ∩ (x.2 ∪ p)).card)
        exact hn (by rw [← e]; exact inter_subset_right)
      rw [inter_union_distrib_left] at lt
      have u := card_union_add_card_inter (q ∩ x.2) (q ∩ p)
      rw [inter_comm q x.2, inter_comm q p] at u lt
      have e : (x.2 ∩ q) ∩ (p ∩ q) = x.2 ∩ p := eq_of_subset_of_card_le
        (fun z hz => mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hz).1).1,
          (mem_inter.mp (mem_inter.mp hz).2).1⟩) (by omega)
      have Bq : x.2 ∩ p ⊆ q := fun z hz => by
        rw [← e] at hz; exact (mem_inter.mp (mem_inter.mp hz).1).2
      have BX : x.2 ∩ p ⊆ X := inter_subset_left.trans gx
      have fib := edge_fiber X (x.2 ∩ p) c (c x.2) igp (edges _ BX igp _)
      have three : ({x.2, p, q} : Finset (Finset α)) ⊆
          ((X.powersetCard 3).filter ((x.2 ∩ p) ⊆ ·)).filter (fun T => c T = c x.2) := by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact mem_filter.mpr ⟨mem_filter.mpr ⟨hg, inter_subset_left⟩, rfl⟩
        rcases mem_insert.mp hz with rfl | hz
        · exact mem_filter.mpr ⟨mem_filter.mpr ⟨hp3, inter_subset_right⟩, cgp.symm⟩
        · rw [mem_singleton.mp hz]
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨hq3, Bq⟩, cgq.symm⟩
      have c3 : ({x.2, p, q} : Finset (Finset α)).card = 3 :=
        card_eq_three.mpr ⟨_, _, _, gp, gq, pq, rfl⟩
      have := card_le_card three
      omega
    have Q4 : (x.2 ∪ p).card = 4 := by have := card_union_add_card_inter x.2 p; omega
    set Q := x.2 ∪ p with hQ
    have QX : Q ⊆ X := union_subset gx px
    have facts : ∀ u ∈ ({x.2, p, q} : Finset (Finset α)),
        u ∈ X.powersetCard 3 ∧ u ⊆ Q ∧ c u = c x.2 := by
      intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact ⟨hg, subset_union_left, rfl⟩
      rcases mem_insert.mp hu with rfl | hu
      · exact ⟨hp3, subset_union_right, cgp.symm⟩
      · rw [mem_singleton.mp hu]; exact ⟨hq3, qsub, cgq.symm⟩
    have off : ({x.2, p, q} : Finset (Finset α)).offDiag ⊆
        (((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).filter (fun y => y.1 ∪ y.2 = Q) := by
      intro y hy
      obtain ⟨h1, h2, ne⟩ := mem_offDiag.mp hy
      obtain ⟨u3, uQ, cu⟩ := facts _ h1
      obtain ⟨v3, vQ, cv⟩ := facts _ h2
      obtain ⟨int, un⟩ := two_faces Q4 uQ vQ (mem_powersetCard.mp u3).2
        (mem_powersetCard.mp v3).2 ne
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨u3, v3⟩, Ne.symm ne,
        cv.trans cu.symm, int⟩, un⟩
    have c3 : ({x.2, p, q} : Finset (Finset α)).card = 3 :=
      card_eq_three.mpr ⟨_, _, _, gp, gq, pq, rfl⟩
    have six := card_le_card off
    rw [offDiag_card, c3] at six
    refine mem_biUnion.mpr ⟨Q, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨QX, Q4⟩, by omega⟩, ?_⟩
    exact mem_filter.mpr
      ⟨mem_product.mpr ⟨subset_union_left ag,
        mem_powersetCard.mpr ⟨subset_union_left, g3⟩⟩, ag⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  calc _ ≤ ∑ Q ∈ ((X.powersetCard 4).filter (fun Q₀ => 6 ≤ ((((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).filter (fun x₁ => x₁.1 ∪ x₁.2 = Q₀)).card)), 12 := sum_le_sum (fun Q hQ => by
          have q4 := (mem_powersetCard.mp (mem_filter.mp hQ).1).2
          rw [incident_flags_card, q4]; decide)
    _ = 12 * (((X.powersetCard 4).filter (fun Q₀ => 6 ≤ ((((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).filter (fun x₁ => x₁.1 ∪ x₁.2 = Q₀)).card))).card := by rw [sum_const, smul_eq_mul, mul_comm]

end OMA.DenseMany
/- END frozen module TriBound12 -/

/- BEGIN frozen module CollisionFibers; SHA256 54e1c5472401163b9d35ef60e82ca2152a42265e5c6bed7606915f812e5c48ba -/
/-
The actual source collision relation, partitioned by the four-point union.
Complete source, UNCOMPILED. Definitions mirror the source predicates exactly.

This file does not assume the collision identity as a hypothesis. It proves
the fiber decomposition and identifies each fiber with ordered equal-color
pairs of distinct faces of its four-set.
-/
namespace W08CollisionFibers
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α]

noncomputable def collisionPairs (X : Finset α) (col : Finset α → ℝ) :
    Finset (Finset α × Finset α) :=
  (X.powersetCard 3 ×ˢ X.powersetCard 3).filter
    (fun uv => uv.2 ≠ uv.1 ∧ col uv.2 = col uv.1 ∧
      (uv.1 ∩ uv.2).card = 2)

noncomputable def collisionFiber (X : Finset α) (col : Finset α → ℝ) (Q : Finset α) :
    Finset (Finset α × Finset α) :=
  (collisionPairs X col).filter (fun uv => uv.1 ∪ uv.2 = Q)

noncomputable def facePairs (Q : Finset α) (col : Finset α → ℝ) :
    Finset (Finset α × Finset α) :=
  (Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter
    (fun uv => uv.1 ≠ uv.2 ∧ col uv.1 = col uv.2)

noncomputable def badFourSets (X : Finset α) (col : Finset α → ℝ) : Finset (Finset α) :=
  (X.powersetCard 4).filter
    (fun Q => ¬ Set.InjOn col (Q.powersetCard 3 : Set (Finset α)))

/-- This count is the source's d3, before using geometry to identify it with d4. -/
noncomputable def denseFourSets (X : Finset α) (col : Finset α → ℝ) : Finset (Finset α) :=
  (X.powersetCard 4).filter (fun Q => 6 ≤ (collisionFiber X col Q).card)

noncomputable def twoPairFourSets (X : Finset α) (col : Finset α → ℝ) : Finset (Finset α) :=
  (X.powersetCard 4).filter (fun Q => (collisionFiber X col Q).card = 4)

noncomputable def monoFourSets (X : Finset α) (col : Finset α → ℝ) : Finset (Finset α) :=
  (X.powersetCard 4).filter
    (fun Q => ∀ T ∈ Q.powersetCard 3, ∀ U ∈ Q.powersetCard 3, col T = col U)

theorem total_eq_sum_fibers (X : Finset α) (col : Finset α → ℝ) :
    (collisionPairs X col).card =
      ∑ Q ∈ X.powersetCard 4, (collisionFiber X col Q).card := by
  classical
  have maps : ∀ uv ∈ collisionPairs X col, uv.1 ∪ uv.2 ∈ X.powersetCard 4 := by
    intro uv huv
    obtain ⟨hprod, _, _, hint⟩ := mem_filter.mp huv
    obtain ⟨h1, h2⟩ := mem_product.mp hprod
    obtain ⟨s1, c1⟩ := mem_powersetCard.mp h1
    obtain ⟨s2, c2⟩ := mem_powersetCard.mp h2
    have hu := card_union_add_card_inter uv.1 uv.2
    exact mem_powersetCard.mpr ⟨union_subset s1 s2, by omega⟩
  simpa only [collisionFiber] using (card_eq_sum_card_fiberwise maps)

/-- The four-point fiber is exactly the finite pair relation on its four faces. -/
theorem fiber_eq_facePairs (X Q : Finset α) (col : Finset α → ℝ)
    (hQX : Q ⊆ X) (hQ4 : Q.card = 4) :
    collisionFiber X col Q = facePairs Q col := by
  classical
  ext uv
  constructor
  · intro h
    obtain ⟨hp, hu⟩ := mem_filter.mp h
    obtain ⟨hprod, hne, hcol, _⟩ := mem_filter.mp hp
    obtain ⟨h1, h2⟩ := mem_product.mp hprod
    obtain ⟨_, h13⟩ := mem_powersetCard.mp h1
    obtain ⟨_, h23⟩ := mem_powersetCard.mp h2
    have s1 : uv.1 ⊆ Q := by rw [← hu]; exact subset_union_left
    have s2 : uv.2 ⊆ Q := by rw [← hu]; exact subset_union_right
    exact mem_filter.mpr
      ⟨mem_product.mpr
        ⟨mem_powersetCard.mpr ⟨s1, h13⟩,
          mem_powersetCard.mpr ⟨s2, h23⟩⟩, hne.symm, hcol.symm⟩
  · intro h
    obtain ⟨hprod, hne, hcol⟩ := mem_filter.mp h
    obtain ⟨h1, h2⟩ := mem_product.mp hprod
    obtain ⟨s1, h13⟩ := mem_powersetCard.mp h1
    obtain ⟨s2, h23⟩ := mem_powersetCard.mp h2
    obtain ⟨hint, hu⟩ := OMA.DenseMany.two_faces hQ4 s1 s2 h13 h23 hne
    exact mem_filter.mpr
      ⟨mem_filter.mpr
        ⟨mem_product.mpr
          ⟨mem_powersetCard.mpr ⟨s1.trans hQX, h13⟩,
            mem_powersetCard.mpr ⟨s2.trans hQX, h23⟩⟩,
          hne.symm, hcol.symm, hint⟩, hu⟩

omit [DecidableEq α] in
theorem four_faces_card (Q : Finset α) (hQ : Q.card = 4) :
    (Q.powersetCard 3).card = 4 := by
  rw [card_powersetCard, hQ]
  decide

end W08CollisionFibers
/- END frozen module CollisionFibers -/

/- BEGIN frozen module ExcessCounting; SHA256 88749fc2dc0a0ca4e96971be9dfad04e3e5d1ead34e8a3a181beddb744e2081a -/
/-
# Actual no-rainbow shadow and vertex budgets, with the sharp incident count

Complete local proof source; UNCOMPILED. No Lean runtime is available here.
This extracts the actual witness construction and finite counting argument from
`OMA.DenseMany.rainbow_refined` in the immutable fork source
`reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.lean`, Git blob
`c4bc6066d8748f3c38ba0e280c4bd90fac92d7f3`, branch head
`9022c04362ddea54f83818720ab39cf3251986c7`.

Original source credit: @bnb9001; inherited fixed-chord/radius coloring by
@ivillar and @Genbox, and shadow/link counts by Marcus Buffett and @lettucrisp.
The extraction uses the existing proved `shadow_budget`, `vertex_bound`, and
`adj_upper`, and substitutes the local `tri_bound12` for `tri_bound`.

The conclusions below are counts of explicitly defined finite sets. No shadow,
vertex, adjacency, or excess budget is assumed. The slack identity retains the
term discarded in the original `sumN` estimate.
-/
namespace W08ExcessCounting
open Finset OMA.DenseMany W08CollisionFibers
open scoped Classical
variable {α : Type*} [DecidableEq α]

noncomputable def vertexTriangles (X : Finset α) (a : α) : Finset (Finset α) :=
  (X.powersetCard 3).filter (a ∈ ·)

noncomputable def fiberMultiplicity (X : Finset α) (c : Finset α → ℝ)
    (a : α) (g : Finset α) : ℕ :=
  ((vertexTriangles X a).filter (fun q => c q = c g)).card

/-- The exact dense-excess expression in the original R3 reduction. -/
noncomputable def excess (X : Finset α) (c : Finset α → ℝ) : ℕ :=
  ∑ a ∈ X, ∑ g ∈ vertexTriangles X a, (fiberMultiplicity X c a g - 12)

/-- Each nonempty color fiber of size `m` contributes `m * (12 - m)`.
Natural subtraction makes the contribution zero when `m ≥ 12`. -/
noncomputable def fiberSlack (X : Finset α) (c : Finset α → ℝ) : ℕ :=
  ∑ a ∈ X, ∑ g ∈ vertexTriangles X a, (12 - fiberMultiplicity X c a g)

/-- The sum of same-color neighbors other than the triangle itself. -/
noncomputable def neighborMass (X : Finset α) (c : Finset α → ℝ) : ℕ :=
  ∑ a ∈ X, ∑ g ∈ vertexTriangles X a, (fiberMultiplicity X c a g - 1)

/-- Five-sets that contain no bad four-set. Under the no-rainbow hypothesis,
every such set has a same-color triangle pair meeting in exactly one vertex. -/
noncomputable def cleanFiveSets (X : Finset α) (c : Finset α → ℝ) :
    Finset (Finset α) :=
  (X.powersetCard 5).filter (fun Y => ¬ ∃ d ∈ badFourSets X c, d ⊆ Y)

lemma fiberMultiplicity_pos (X : Finset α) (c : Finset α → ℝ)
    (a : α) (g : Finset α) (hg : g ∈ vertexTriangles X a) :
    1 ≤ fiberMultiplicity X c a g := by
  have hp : 0 < ((vertexTriangles X a).filter (fun q => c q = c g)).card :=
    card_pos.mpr ⟨g, mem_filter.mpr ⟨hg, rfl⟩⟩
  exact hp

/-- Exact replacement for the source's lossy `sumN` inequality. No no-rainbow,
fixed-chord, or geometric assumption is required for this identity. -/
theorem neighborMass_add_slack (X : Finset α) (c : Finset α → ℝ)
    (hX : X.card = 37) :
    neighborMass X c + fiberSlack X c = 256410 + excess X c := by
  have per (a : α) (ha : a ∈ X) :
      (∑ g ∈ vertexTriangles X a, (fiberMultiplicity X c a g - 1)) +
        (∑ g ∈ vertexTriangles X a, (12 - fiberMultiplicity X c a g)) =
      6930 + ∑ g ∈ vertexTriangles X a, (fiberMultiplicity X c a g - 12) := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ g ∈ vertexTriangles X a, (11 + (fiberMultiplicity X c a g - 12)) := by
        apply sum_congr rfl
        intro g hg
        have hm := fiberMultiplicity_pos X c a g hg
        omega
      _ = _ := by
        rw [sum_add_distrib, sum_const, smul_eq_mul]
        have hcard : (vertexTriangles X a).card = 630 := Gv_card X hX ha
        rw [hcard]
  unfold neighborMass fiberSlack excess
  rw [← sum_add_distrib]
  calc
    _ = ∑ a ∈ X, (6930 + ∑ g ∈ vertexTriangles X a,
        (fiberMultiplicity X c a g - 12)) := sum_congr rfl per
    _ = _ := by rw [sum_add_distrib, sum_const, hX, smul_eq_mul]

end W08ExcessCounting
/- END frozen module ExcessCounting -/

/- BEGIN frozen module SourceGraphSlack; SHA256 f7b6c72f3e73643dd1251694319ab299f36a37c2e03988ecea310d85450f288f -/
/-
# Retain the exact finite-graph slack in the original vertex budget

Complete local proof source; UNCOMPILED. No Lean runtime is available here.
The adjacency, middle, triangle-flag and W-row predicates below reproduce
the original R3 vertex proof. Their relation to the generic graph counts is
proved explicitly. The final theorem copies original steps 1 and 2 and uses
the proved degree/slack identity instead of the lossy steps 4 and 5.

Original source: Git blob c4bc6066d8748f3c38ba0e280c4bd90fac92d7f3, credited
to @bnb9001 with its inherited @ivillar, @Genbox, Marcus Buffett and
@lettucrisp fixed-chord and counting inputs. No original source is modified.
-/
namespace W08SourceGraphSlack
open Finset OMA.DenseMany W08ExcessCounting
open scoped Classical
variable {α : Type*} [DecidableEq α]

/-- The exact original source adjacency guard. -/
def Adj (c : Finset α → ℝ) (a : α) (g h : Finset α) : Prop :=
  a ∈ g ∧ a ∈ h ∧ g ≠ h ∧ c g = c h ∧ (g ∩ h).card = 2

noncomputable def adjacentTriangles (X : Finset α) (c : Finset α → ℝ)
    (a : α) (g : Finset α) : Finset (Finset α) :=
  (vertexTriangles X a).filter (Adj c a g)

lemma adjacentTriangles_explicit (X : Finset α) (c : Finset α → ℝ) (a : α)
    (g : Finset α) : adjacentTriangles X c a g =
      ((X.powersetCard 3).filter (a ∈ ·)).filter
        (fun h => a ∈ g ∧ a ∈ h ∧ g ≠ h ∧ c g = c h ∧ (g ∩ h).card = 2) := by
  ext h
  simp only [adjacentTriangles, vertexTriangles, Adj, mem_filter]

/-- The exact existential middle predicate in original steps 4 and 5. -/
def Middle (X : Finset α) (c : Finset α → ℝ) (a : α) (g : Finset α) : Prop :=
  ∃ u ∈ adjacentTriangles X c a g, ∃ v ∈ adjacentTriangles X c a g,
    u ≠ v ∧ (u ∩ v).card ≠ 2

noncomputable def middleFlags (X : Finset α) (c : Finset α → ℝ) (a : α) :
    Finset (Finset α) :=
  (vertexTriangles X a).filter (Middle X c a)

/-- This preserves the original 2≤degree and negated-middle flag guard. -/
noncomputable def triangleFlags (X : Finset α) (c : Finset α → ℝ) (a : α) :
    Finset (Finset α) :=
  (vertexTriangles X a).filter (fun g =>
    2 ≤ (adjacentTriangles X c a g).card ∧ ¬ Middle X c a g)

/-- The actual W row in the original vertex proof, including its color-fiber
erase, non-edge intersection guard, and unrestricted triangle witness domain. -/
noncomputable def WRow (X : Finset α) (c : Finset α → ℝ) (a : α)
    (g : Finset α) : Finset (Finset α) :=
  (((vertexTriangles X a).filter (fun q => c q = c g)).erase g).filter (fun q =>
    (g ∩ q).card ≠ 2 ∧
      ∃ h ∈ X.powersetCard 3, Adj c a g h ∧ Adj c a q h)

noncomputable def adjacencyMass (X : Finset α) (c : Finset α → ℝ) (a : α) : ℕ :=
  ∑ g ∈ vertexTriangles X a, (adjacentTriangles X c a g).card

noncomputable def vertexNeighborMass (X : Finset α) (c : Finset α → ℝ) (a : α) : ℕ :=
  ∑ g ∈ vertexTriangles X a,
    (((vertexTriangles X a).filter (fun q => c q = c g)).card - 1)

noncomputable def Phi (X : Finset α) (c : Finset α → ℝ) (a : α) : ℕ :=
  W08GraphSlack.phi (vertexTriangles X a) (Adj c a)

lemma adj_symmetric (c : Finset α → ℝ) (a : α) : ∀ ⦃g h⦄, Adj c a g h → Adj c a h g := by
  intro g h hgh
  exact OMA.DenseMany.adjR_symm hgh

lemma adj_irreflexive (c : Finset α → ℝ) (a : α) : ∀ g, ¬ Adj c a g g := by
  intro g h
  exact h.2.2.1 rfl

lemma graph_middle_iff (X : Finset α) (c : Finset α → ℝ) (a : α) (g : Finset α) :
    W08GraphSlack.IsOpenMiddle (vertexTriangles X a) (Adj c a) g ↔
      Middle X c a g := by
  constructor
  · rintro ⟨u, hu, v, hv, ne, nonadj⟩
    have hgu : Adj c a g u := (mem_filter.mp hu).2
    have hgv : Adj c a g v := (mem_filter.mp hv).2
    refine ⟨u, hu, v, hv, ne, ?_⟩
    intro hi
    exact nonadj ⟨hgu.2.1, hgv.2.1, ne,
      hgu.2.2.2.1.symm.trans hgv.2.2.2.1, hi⟩
  · rintro ⟨u, hu, v, hv, ne, hi⟩
    exact ⟨u, hu, v, hv, ne, fun h => hi h.2.2.2.2⟩

lemma graph_middleFlags_eq (X : Finset α) (c : Finset α → ℝ) (a : α) :
    W08GraphSlack.middleVertices (vertexTriangles X a) (Adj c a) = middleFlags X c a := by
  apply filter_congr
  intro g _
  exact graph_middle_iff X c a g

lemma graph_triangleFlags_eq (X : Finset α) (c : Finset α → ℝ) (a : α) :
    W08GraphSlack.triangleVertices (vertexTriangles X a) (Adj c a) =
      triangleFlags X c a := by
  apply filter_congr
  intro g _
  change (2 ≤ (adjacentTriangles X c a g).card ∧
      ¬ W08GraphSlack.IsOpenMiddle (vertexTriangles X a) (Adj c a) g) ↔
    (2 ≤ (adjacentTriangles X c a g).card ∧ ¬ Middle X c a g)
  rw [graph_middle_iff X c a g]

/-- Common adjacency forces equal colors; on such endpoints, nonadjacency
is exactly the source intersection-cardinality guard. -/
lemma twoStepRow_eq_WRow (X : Finset α) (c : Finset α → ℝ) (a : α)
    (g : Finset α) :
    W08GraphSlack.twoStepRow (vertexTriangles X a) (Adj c a) g = WRow X c a g := by
  ext q
  constructor
  · intro hq
    obtain ⟨hqG, ne, nonadj, h, hhG, hgh, hqh⟩ := mem_filter.mp hq
    have color : c q = c g := hqh.2.2.2.1.trans hgh.2.2.2.1.symm
    have inter : (g ∩ q).card ≠ 2 := by
      intro h2
      exact nonadj ⟨hgh.1, hqh.1, ne, color.symm, h2⟩
    exact mem_filter.mpr
      ⟨mem_erase.mpr ⟨ne.symm, mem_filter.mpr ⟨hqG, color⟩⟩,
        inter, h, (mem_filter.mp hhG).1, hgh, hqh⟩
  · intro hq
    obtain ⟨hqN, inter, h, hh3, hgh, hqh⟩ := mem_filter.mp hq
    obtain ⟨ne, hqC⟩ := mem_erase.mp hqN
    obtain ⟨hqG, _⟩ := mem_filter.mp hqC
    exact mem_filter.mpr ⟨hqG, ne.symm, (fun hgq => inter hgq.2.2.2.2),
      h, mem_filter.mpr ⟨hh3, hgh.2.1⟩, hgh, hqh⟩

lemma twoStepPairs_card_eq_source_sum (X : Finset α) (c : Finset α → ℝ) (a : α) :
    (W08GraphSlack.twoStepPairs (vertexTriangles X a) (Adj c a)).card =
      ∑ g ∈ vertexTriangles X a, (WRow X c a g).card := by
  rw [W08GraphSlack.twoStepPairs_card_eq_sum_rows]
  apply sum_congr rfl
  intro g _
  rw [twoStepRow_eq_WRow]

lemma degree_cap (X : Finset α) (c : Finset α → ℝ)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r,
      ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2)
    (a : α) (g : Finset α) (hg : g ∈ vertexTriangles X a) :
    (W08GraphSlack.neighbors (vertexTriangles X a) (Adj c a) g).card ≤ 2 := by
  obtain ⟨hg3, ag⟩ := mem_filter.mp hg
  refine le_trans (card_le_card ?_) (partner_le X c edges hg3 ag)
  intro h hh
  simp only [W08GraphSlack.neighbors, vertexTriangles, mem_filter, Adj] at hh ⊢
  exact ⟨hh.1.1, hh.2⟩

theorem source_incidence_identity (X : Finset α) (c : Finset α → ℝ)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r,
      ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2)
    (a : α) :
    2 * (middleFlags X c a).card =
      (∑ g ∈ vertexTriangles X a, (WRow X c a g).card) +
        (W08GraphSlack.doubleCommonPairs (vertexTriangles X a) (Adj c a)).card := by
  have h := W08GraphSlack.incidence_identity (vertexTriangles X a) (Adj c a)
    (adj_symmetric c a) (degree_cap X c edges a)
  rw [graph_middleFlags_eq, twoStepPairs_card_eq_source_sum] at h
  exact h

theorem source_phi_partition (X : Finset α) (c : Finset α → ℝ)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r,
      ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2)
    (a : α) :
    Phi X c a +
        (W08GraphSlack.degreeOneVertices (vertexTriangles X a) (Adj c a)).card +
        (triangleFlags X c a).card +
        (W08GraphSlack.doubleCommonPairs (vertexTriangles X a) (Adj c a)).card =
      (vertexTriangles X a).card := by
  have h := W08GraphSlack.phi_partition (vertexTriangles X a) (Adj c a)
    (adj_symmetric c a) (degree_cap X c edges a)
  rw [graph_triangleFlags_eq] at h
  exact h

/-- The exact degree/slack identity, in the original source's W-row notation. -/
theorem source_degree_identity (X : Finset α) (c : Finset α → ℝ)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r,
      ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2)
    (a : α) :
    adjacencyMass X c a + Phi X c a =
      (vertexTriangles X a).card + (triangleFlags X c a).card +
        ∑ g ∈ vertexTriangles X a, (WRow X c a g).card := by
  have h := W08GraphSlack.degreeMass_add_phi (vertexTriangles X a) (Adj c a)
    (adj_symmetric c a) (degree_cap X c edges a)
  rw [graph_triangleFlags_eq, twoStepPairs_card_eq_source_sum] at h
  exact h

/- The original vertex budget with its exact nonnegative graph slack retained.
The original configuration, witness and cleanliness hypotheses are unchanged. -/
set_option maxHeartbeats 2400000 in
theorem vertex_bound_with_graph_slack (X : Finset α) (c : Finset α → ℝ) (hX : X.card = 37)
    (edges : ∀ B⊆X, B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2)
    {a : α} (ha : a ∈ X) (Ea : Finset (Finset α)) (p q : Finset α → Finset α)
    (hE : ∀ Y ∈ Ea, p Y ∈ X.powersetCard 3 ∧ q Y ∈ X.powersetCard 3 ∧ c (p Y) = c (q Y) ∧
       p Y ∩ q Y = {a} ∧ p Y ∪ q Y = Y)
    (clean : ∀ Y ∈ Ea, ∀ g ∈ X.powersetCard 3, ∀ h ∈ X.powersetCard 3, g ≠ h → c g = c h →
       (g ∪ h).card = 4 → ¬ g ∪ h ⊆ Y) :
    2 * Ea.card + 2 * adjacencyMass X c a + Phi X c a ≤
      vertexNeighborMass X c a + 630 + (triangleFlags X c a).card := by
  set G := ((X.powersetCard 3).filter (a ∈ ·)) with hG
  have G3 : ∀ g ∈ G, g ∈ X.powersetCard 3 ∧ a ∈ g := fun g hg => mem_filter.mp hg
  have Gcard : G.card = 630 := by
    have e : G = (X.powersetCard 3).filter ({a} ⊆ ·) := by
      rw [hG]; exact filter_congr (fun T _ => singleton_subset_iff.symm)
    rw [e, card_filter_powersetCard_subset _ _ _ (singleton_subset_iff.mpr ha) (by simp), hX,
      card_singleton]; decide
  have Ale : ∀ g ∈ G, (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ≤ 2 := by
    intro g hg
    exact (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans
      (partner_le X c edges (G3 g hg).1 (G3 g hg).2)
  let N (g : Finset α) := (G.filter (fun q => c q = c g)).erase g
  let W (g : Finset α) := (N g).filter (fun q => (g ∩ q).card ≠ 2 ∧
    ∃ h ∈ X.powersetCard 3, (a ∈ g ∧ a ∈ h ∧ g ≠ h ∧ c g = c h ∧ (g ∩ h).card = 2) ∧ (a ∈ q ∧ a ∈ h ∧ q ≠ h ∧ c q = c h ∧ (q ∩ h).card = 2))
  let Eg (g : Finset α) := Ea.filter (fun Y => p Y = g ∨ q Y = g)
  have aE : ∀ Y ∈ Ea, a ∈ p Y ∧ a ∈ q Y := by
    intro Y hY
    have : a ∈ p Y ∩ q Y := by rw [(hE Y hY).2.2.2.1]; exact mem_singleton_self a
    exact mem_inter.mp this
  -- step 1: three disjoint kinds of partners
  have step1 : ∀ g ∈ G, (Eg g).card + (W g).card + (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ≤ (N g).card := by
    intro g hg
    obtain ⟨g3, ag⟩ := G3 g hg
    have splitN := card_filter_add_card_filter_not (s := N g) (fun q => (g ∩ q).card = 2)
    have splitM := card_filter_add_card_filter_not
      (s := (N g).filter (fun q => ¬ (g ∩ q).card = 2))
      (fun q => ∃ h ∈ X.powersetCard 3, (a ∈ g ∧ a ∈ h ∧ g ≠ h ∧ c g = c h ∧ (g ∩ h).card = 2) ∧ (a ∈ q ∧ a ∈ h ∧ q ≠ h ∧ c q = c h ∧ (q ∩ h).card = 2))
    have hA : (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ≤ ((N g).filter (fun q => (g ∩ q).card = 2)).card := by
      apply card_le_card
      intro q hq
      obtain ⟨hqG, adj⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨adj.2.2.1.symm, mem_filter.mpr ⟨hqG, adj.2.2.2.1.symm⟩⟩,
        adj.2.2.2.2⟩
    have hW : W g = ((N g).filter (fun q => ¬ (g ∩ q).card = 2)).filter
        (fun q => ∃ h ∈ X.powersetCard 3, (a ∈ g ∧ a ∈ h ∧ g ≠ h ∧ c g = c h ∧ (g ∩ h).card = 2) ∧ (a ∈ q ∧ a ∈ h ∧ q ≠ h ∧ c q = c h ∧ (q ∩ h).card = 2)) := by
      simp only [W, filter_filter]
    let other (Y : Finset α) := if p Y = g then q Y else p Y
    have key : ∀ Y ∈ Eg g, other Y ∈ X.powersetCard 3 ∧ c (other Y) = c g ∧
        g ∩ other Y = {a} ∧ g ∪ other Y = Y := by
      intro Y hY
      obtain ⟨hYE, hg'⟩ := mem_filter.mp hY
      obtain ⟨p3, q3, col, int, un⟩ := hE Y hYE
      by_cases e : p Y = g
      · simp only [other, if_pos e]
        refine ⟨q3, ?_, ?_, ?_⟩ <;> rw [← e]
        · exact col.symm
        · exact int
        · exact un
      · have e2 : q Y = g := hg'.resolve_left e
        simp only [other, if_neg e]
        refine ⟨p3, ?_, ?_, ?_⟩ <;> rw [← e2]
        · exact col
        · rw [inter_comm]; exact int
        · rw [union_comm]; exact un
    have hEle : (Eg g).card ≤ (((N g).filter (fun q => ¬ (g ∩ q).card = 2)).filter
        (fun q => ¬ ∃ h ∈ X.powersetCard 3, (a ∈ g ∧ a ∈ h ∧ g ≠ h ∧ c g = c h ∧ (g ∩ h).card = 2) ∧ (a ∈ q ∧ a ∈ h ∧ q ≠ h ∧ c q = c h ∧ (q ∩ h).card = 2))).card := by
      apply card_le_card_of_injOn other
      · intro Y hY
        obtain ⟨o3, oc, oi, ou⟩ := key Y hY
        have hYE := (mem_filter.mp hY).1
        have ao : a ∈ other Y := by
          have : a ∈ g ∩ other Y := by rw [oi]; exact mem_singleton_self a
          exact (mem_inter.mp this).2
        have ne : other Y ≠ g := by
          intro h
          rw [h, inter_self] at oi
          have := (mem_powersetCard.mp g3).2
          rw [oi, card_singleton] at this
          omega
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨ne, mem_filter.mpr
          ⟨mem_filter.mpr ⟨o3, ao⟩, oc⟩⟩, by rw [oi, card_singleton]; omega⟩, ?_⟩
        exact no_middle g3 oi ou (clean Y hYE)
      · intro Y hY Z hZ e
        rw [← (key Y hY).2.2.2, ← (key Z hZ).2.2.2]
        exact congrArg (g ∪ ·) e
    rw [hW]
    omega
  -- step 2: each E-set is counted at both of its triangles
  have step2 : 2 * Ea.card ≤ ∑ g ∈ G, (Eg g).card := by
    rw [exchange G Ea (fun g Y => p Y = g ∨ q Y = g)]
    calc 2 * Ea.card = ∑ Y ∈ Ea, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum (fun Y hY => by
          obtain ⟨p3, q3, -, int, -⟩ := hE Y hY
          have ne : p Y ≠ q Y := by
            intro h
            rw [h, inter_self] at int
            have := (mem_powersetCard.mp q3).2
            rw [int, card_singleton] at this
            omega
          have sub : ({p Y, q Y} : Finset (Finset α)) ⊆ G.filter (fun g => p Y = g ∨ q Y = g) := by
            intro z hz
            rcases mem_insert.mp hz with rfl | hz
            · exact mem_filter.mpr ⟨mem_filter.mpr ⟨p3, (aE Y hY).1⟩, Or.inl rfl⟩
            · rw [mem_singleton.mp hz]
              exact mem_filter.mpr ⟨mem_filter.mpr ⟨q3, (aE Y hY).2⟩, Or.inr rfl⟩
          have := card_le_card sub
          rw [card_pair ne] at this
          exact this)
  have s1 := sum_le_sum step1
  simp only [sum_add_distrib] at s1
  have hN : ∀ g ∈ G, (N g).card = (G.filter (fun q => c q = c g)).card - 1 := by
    intro g hg
    exact card_erase_of_mem (mem_filter.mpr ⟨hg, rfl⟩ : g ∈ G.filter (fun q => c q = c g))
  rw [sum_congr rfl hN] at s1
  have row_agrees (g : Finset α) : W g = WRow X c a g := by
    ext z
    constructor <;> intro hz <;>
      exact mem_filter.mpr ⟨(mem_filter.mp hz).1, (mem_filter.mp hz).2⟩
  have partners : (∑ g ∈ G, (Eg g).card) +
      (∑ g ∈ vertexTriangles X a, (WRow X c a g).card) +
      adjacencyMass X c a ≤ vertexNeighborMass X c a := by
    simpa only [row_agrees, hG, adjacencyMass, adjacentTriangles_explicit,
      vertexNeighborMass, vertexTriangles] using s1
  have degree := source_degree_identity X c edges a
  have size : (vertexTriangles X a).card = 630 := Gcard
  rw [size] at degree
  have finish (e ne nw na ph nt total : ℕ)
      (h1 : 2 * e ≤ ne) (h2 : ne + nw + na ≤ total)
      (h3 : na + ph = 630 + nt + nw) :
      2 * e + 2 * na + ph ≤ total + 630 + nt := by omega
  exact finish _ _ _ _ _ _ _ step2 partners degree

end W08SourceGraphSlack
/- END frozen module SourceGraphSlack -/

/- BEGIN frozen module NoRainbowGraphBudget; SHA256 584f99d237ccdcf4e1c8796f0d67bada52b0c9248724ae599fb601781b68285c -/
/-
# Actual global no-rainbow budget with the finite-graph slack retained

Complete local proof source; UNCOMPILED. No Lean runtime is available here.
The clean-five witnesses, their assignment to a vertex, ordered adjacency
count, and exceptional-flag count are extracted from the pinned original
R3 argument. The new vertex theorem retains Phi in that same construction.
The graph-profile lower bound is derived from actual degree and flag counts.
No geometric bound on double-common-neighbor pairs is assumed in this file.
-/
namespace W08NoRainbowGraph
open Finset OMA.DenseMany W08ExcessCounting W08CollisionFibers W08SourceGraphSlack
open scoped Classical
variable {α : Type*} [DecidableEq α]

noncomputable def phiTotal (X : Finset α) (c : Finset α → ℝ) : ℕ :=
  ∑ a ∈ X, Phi X c a

noncomputable def adjacencyTotal (X : Finset α) (c : Finset α → ℝ) : ℕ :=
  ∑ a ∈ X, adjacencyMass X c a

noncomputable def degreeOneTotal (X : Finset α) (c : Finset α → ℝ) : ℕ :=
  ∑ a ∈ X, (W08GraphSlack.degreeOneVertices (vertexTriangles X a) (Adj c a)).card

noncomputable def triangleTotal (X : Finset α) (c : Finset α → ℝ) : ℕ :=
  ∑ a ∈ X, (triangleFlags X c a).card

noncomputable def doublePairTotal (X : Finset α) (c : Finset α → ℝ) : ℕ :=
  ∑ a ∈ X, (W08GraphSlack.doubleCommonPairs (vertexTriangles X a) (Adj c a)).card

/-- Every ordered edge-sharing collision appears at its two common vertices.
This is the exact original sumA proof, with its conclusion named. -/
theorem adjacency_total_ge (X : Finset α) (c : Finset α → ℝ) :
    2 * (collisionPairs X c).card ≤ adjacencyTotal X c := by
  simp only [collisionPairs, adjacencyTotal, adjacencyMass, adjacentTriangles_explicit,
    vertexTriangles]
  have step (a : α) : ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card =
      ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x => (a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2))).card := by
    rw [card_filter_prod (X.powersetCard 3) (X.powersetCard 3) ((fun v2ₑ v3ₑ => (a ∈ v2ₑ ∧ a ∈ v3ₑ ∧ v2ₑ ≠ v3ₑ ∧ c v2ₑ = c v3ₑ ∧ (v2ₑ ∩ v3ₑ).card = 2)))]
    rw [← sum_filter_add_sum_filter_not (X.powersetCard 3) (a ∈ ·)]
    have z : ∑ g ∈ (X.powersetCard 3).filter (fun g => ¬ a ∈ g),
        ((X.powersetCard 3).filter ((fun v3ₑ => (a ∈ g ∧ a ∈ v3ₑ ∧ g ≠ v3ₑ ∧ c g = c v3ₑ ∧ (g ∩ v3ₑ).card = 2)))).card = 0 := by
      apply sum_eq_zero
      intro g hg
      apply card_eq_zero.mpr
      apply filter_eq_empty_iff.mpr
      intro x _ h
      exact (mem_filter.mp hg).2 h.1
    rw [z, add_zero]
    apply sum_congr rfl
    intro g hg
    congr 1
    ext x
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.2.1⟩, h.2⟩⟩
  simp only [step]
  rw [exchange X (X.powersetCard 3 ×ˢ X.powersetCard 3) (fun a x => (a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2))]
  rw [card_eq_sum_ones, mul_sum]
  have hsub : (X.powersetCard 3 ×ˢ X.powersetCard 3).filter
      (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2) ⊆
      X.powersetCard 3 ×ˢ X.powersetCard 3 := filter_subset _ _
  refine le_trans ?_ (sum_le_sum_of_subset hsub)
  apply sum_le_sum
  intro x hx
  obtain ⟨hx, ne, col, int⟩ := mem_filter.mp hx
  obtain ⟨h1, -⟩ := mem_product.mp hx
  have : X.filter (fun a => (a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2)) = x.1 ∩ x.2 := by
    ext z
    simp only [mem_filter, mem_inter]
    constructor
    · intro h; exact ⟨h.2.1, h.2.2.1⟩
    · intro h
      exact ⟨(mem_powersetCard.mp h1).1 h.1, h.1, h.2, Ne.symm ne, col.symm, int⟩
  rw [this, int]
  omega


/-- Sum the actual exceptional source flags using the frozen sharp12 theorem. -/
theorem triangle_total_le (X : Finset α) (c : Finset α → ℝ)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r,
      ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2) :
    triangleTotal X c ≤ 12 * (denseFourSets X c).card := by
  simp only [triangleTotal, denseFourSets, collisionFiber, collisionPairs]
  refine le_trans (le_of_eq ?_) (tri_bound12 X c edges)
  rw [card_filter_prod X (X.powersetCard 3)
    (fun a g => a ∈ g ∧ 2 ≤ (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ∧ ¬ (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))]
  apply sum_congr rfl
  intro a _
  congr 1
  ext g
  simp only [triangleFlags, vertexTriangles, Middle, adjacentTriangles_explicit, mem_filter]
  tauto


/-- Sum the exact component-free vertex partition over the actual triangles. -/
theorem graph_partition_total (X : Finset α) (c : Finset α → ℝ)
    (hX : X.card = 37)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r,
      ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2) :
    phiTotal X c + degreeOneTotal X c + triangleTotal X c + doublePairTotal X c = 23310 := by
  have per (a : α) (ha : a ∈ X) :
      Phi X c a +
        (W08GraphSlack.degreeOneVertices (vertexTriangles X a) (Adj c a)).card +
        (triangleFlags X c a).card +
        (W08GraphSlack.doubleCommonPairs (vertexTriangles X a) (Adj c a)).card = 630 := by
    have h := source_phi_partition X c edges a
    have size : (vertexTriangles X a).card = 630 := Gv_card X hX ha
    rw [size] at h
    exact h
  have h := sum_congr rfl per
  simpa only [phiTotal, degreeOneTotal, triangleTotal, doublePairTotal,
    sum_add_distrib, sum_const, hX, smul_eq_mul] using h

/-- Degree-one vertices plus all degrees are at most twice the vertex count.
Combined with the actual ordered-collision incidence this yields the needed
global degree-one bound. -/
theorem degreeOne_add_two_collisions_le (X : Finset α) (c : Finset α → ℝ)
    (hX : X.card = 37)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r,
      ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2) :
    degreeOneTotal X c + 2 * (collisionPairs X c).card ≤ 46620 := by
  have per (a : α) (ha : a ∈ X) :
      (W08GraphSlack.degreeOneVertices (vertexTriangles X a) (Adj c a)).card +
        adjacencyMass X c a ≤ 1260 := by
    have partition := W08GraphSlack.vertex_partition (vertexTriangles X a) (Adj c a)
      (degree_cap X c edges a)
    have degree := W08GraphSlack.degree_identity (vertexTriangles X a) (Adj c a)
      (degree_cap X c edges a)
    have size : (vertexTriangles X a).card = 630 := Gv_card X hX ha
    change (W08GraphSlack.degreeOneVertices (vertexTriangles X a) (Adj c a)).card +
      W08GraphSlack.degreeMass (vertexTriangles X a) (Adj c a) ≤ 1260
    omega
  have summed := sum_le_sum per
  have bound : degreeOneTotal X c + adjacencyTotal X c ≤ 46620 := by
    simpa only [degreeOneTotal, adjacencyTotal, sum_add_distrib,
      sum_const, hX, smul_eq_mul] using summed
  have incidence := adjacency_total_ge X c
  omega

/-- The lower bound for actual total graph slack before any geometric
double-common-neighbor estimate. It is independent of no-rainbow. -/
theorem phi_lower_bound (X : Finset α) (c : Finset α → ℝ)
    (hX : X.card = 37)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r,
      ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2) :
    21978 ≤ phiTotal X c + 2 * (22644 - (collisionPairs X c).card) +
      12 * (denseFourSets X c).card + doublePairTotal X c := by
  have partition := graph_partition_total X c hX edges
  have one := degreeOne_add_two_collisions_le X c hX edges
  have triangles := triangle_total_le X c edges
  have cap : (collisionPairs X c).card ≤ 22644 := adj_upper X c hX edges
  have delta : 22644 - (collisionPairs X c).card + (collisionPairs X c).card = 22644 :=
    Nat.sub_add_cancel cap
  omega

/-- Actual clean-five witnesses, shadow count, and refined vertex sum.
The original no-rainbow hypothesis is the only source of the witnesses. -/
theorem no_rainbow_raw_budget (X : Finset α) (c : Finset α → ℝ)
    (hX : X.card = 37)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r,
      ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2)
    (no : ∀ Y ⊆ X, Y.card = 5 →
      ¬ Set.InjOn c (Y.powersetCard 3 : Set (Finset α))) :
    389277 ≤ (cleanFiveSets X c).card + 25 * (badFourSets X c).card ∧
    2 * (cleanFiveSets X c).card + 4 * (collisionPairs X c).card + phiTotal X c ≤
      neighborMass X c + 23310 + 12 * (denseFourSets X c).card ∧
    (collisionPairs X c).card ≤ 22644 := by
  set D := (X.powersetCard 4).filter
    (fun Q => ¬ Set.InjOn c (Q.powersetCard 3 : Set (Finset α))) with hD
  set E := (X.powersetCard 5).filter fun Y => ¬ ∃ d∈D, d⊆Y with hEdef
  have dX : D ⊆ X.powersetCard 4 := filter_subset _ _
  have pick (Y : Finset α) (hY : Y ∈ E) :
      ∃ p q : Finset α, p ∈ X.powersetCard 3 ∧ q ∈ X.powersetCard 3 ∧
        c p = c q ∧ (p ∩ q).card = 1 ∧ p ∪ q = Y := by
    obtain ⟨hY5, nod⟩ := mem_filter.mp hY
    obtain ⟨yx, sy⟩ := mem_powersetCard.mp hY5
    have hb := no Y yx sy
    simp only [Set.InjOn, not_forall] at hb
    obtain ⟨p, hp, q, hq, col, ne⟩ := hb
    obtain ⟨py, sp⟩ := mem_powersetCard.mp (mem_coe.mp hp)
    obtain ⟨qy, sq⟩ := mem_powersetCard.mp (mem_coe.mp hq)
    have un : p ∪ q ⊆ Y := union_subset py qy
    have u := card_union_add_card_inter p q
    have le3 : (p ∩ q).card ≤ 2 := by
      by_contra h
      have e1 := eq_of_subset_of_card_le (inter_subset_left (s₁ := p) (s₂ := q)) (by omega)
      have e2 := eq_of_subset_of_card_le (inter_subset_right (s₁ := p) (s₂ := q)) (by omega)
      exact ne (e1.symm.trans e2)
    have not2 : (p ∩ q).card ≠ 2 := by
      intro h2
      apply nod
      refine ⟨p ∪ q, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨un.trans yx, by omega⟩, ?_⟩, un⟩
      intro inj
      exact ne (inj (mem_powersetCard.mpr ⟨subset_union_left, sp⟩)
        (mem_powersetCard.mpr ⟨subset_union_right, sq⟩) col)
    have le5 := card_le_card un
    refine ⟨p, q, mem_powersetCard.mpr ⟨py.trans yx, sp⟩, mem_powersetCard.mpr ⟨qy.trans yx, sq⟩,
      col, by omega, eq_of_subset_of_card_le un (by omega)⟩
  choose! p q pair using pick
  let Ea (a : α) := E.filter (fun Y => a ∈ p Y ∩ q Y)
  have clean : ∀ Y ∈ E, ∀ g ∈ X.powersetCard 3, ∀ h ∈ X.powersetCard 3, g ≠ h → c g = c h →
      (g ∪ h).card = 4 → ¬ g ∪ h ⊆ Y := by
    intro Y hY g hg h hh ne col c4 sub
    obtain ⟨hY5, nod⟩ := mem_filter.mp hY
    apply nod
    refine ⟨g ∪ h, mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨sub.trans (mem_powersetCard.mp hY5).1, c4⟩, ?_⟩, sub⟩
    intro inj
    exact ne (inj (mem_powersetCard.mpr ⟨subset_union_left, (mem_powersetCard.mp hg).2⟩)
      (mem_powersetCard.mpr ⟨subset_union_right, (mem_powersetCard.mp hh).2⟩) col)
  have vb : ∀ a ∈ X,
      2 * (Ea a).card + 2 * adjacencyMass X c a + Phi X c a ≤
        vertexNeighborMass X c a + 630 + (triangleFlags X c a).card := by
    intro a ha
    apply vertex_bound_with_graph_slack X c hX edges ha (Ea a) p q
    · intro Y hY
      obtain ⟨hYE, aI⟩ := mem_filter.mp hY
      obtain ⟨p3, q3, col, i1, un⟩ := pair Y hYE
      obtain ⟨b, hb⟩ := card_eq_one.mp i1
      rw [hb, mem_singleton] at aI
      rw [← aI] at hb
      exact ⟨p3, q3, col, hb, un⟩
    · intro Y hY
      exact clean Y (mem_filter.mp hY).1
  -- summing over vertices
  have sumE : ∑ a ∈ X, (Ea a).card = E.card := by
    change (∑ a ∈ X, (E.filter (fun Y => a ∈ p Y ∩ q Y)).card) = _
    rw [exchange X E (fun a Y => a ∈ p Y ∩ q Y)]
    rw [card_eq_sum_ones E]
    apply sum_congr rfl
    intro Y hY
    obtain ⟨p3, -, -, i1, -⟩ := pair Y hY
    have : X.filter (fun a => a ∈ p Y ∩ q Y) = p Y ∩ q Y := by
      ext z
      simp only [mem_filter]
      exact ⟨And.right, fun h => ⟨(mem_powersetCard.mp p3).1 (mem_inter.mp h).1, h⟩⟩
    rw [this, i1]
  have sumA := adjacency_total_ge X c
  have sumT := triangle_total_le X c edges
  have total := sum_le_sum vb
  simp only [sum_add_distrib, ← mul_sum, sum_const, hX, smul_eq_mul, sumE] at total
  change 2 * E.card + 2 * adjacencyTotal X c + phiTotal X c ≤
    neighborMass X c + 23310 + triangleTotal X c at total
  have shadow := shadow_budget X D hX dX
  have parts := card_filter_add_card_filter_not (s := X.powersetCard 5)
    (fun Y => ∃ d ∈ D, d ⊆ Y)
  rw [← hEdef, card_powersetCard, hX,
    show Nat.choose 37 5 = 435897 by decide] at parts
  refine ⟨?_, ?_, ?_⟩
  · change 389277 ≤ E.card + 25 * D.card
    omega
  · change 2 * E.card + 4 * (collisionPairs X c).card + phiTotal X c ≤
      neighborMass X c + 23310 + 12 * (denseFourSets X c).card
    omega
  · exact adj_upper X c hX edges


/-- Bundle the actual raw no-rainbow budget with the actual graph-profile
lower bound for downstream geometric and packing composition. -/
theorem no_rainbow_graph_budgets (X : Finset α) (c : Finset α → ℝ)
    (hX : X.card = 37)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r,
      ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2)
    (no : ∀ Y ⊆ X, Y.card = 5 →
      ¬ Set.InjOn c (Y.powersetCard 3 : Set (Finset α))) :
    389277 ≤ (cleanFiveSets X c).card + 25 * (badFourSets X c).card ∧
    2 * (cleanFiveSets X c).card + 4 * (collisionPairs X c).card + phiTotal X c ≤
      neighborMass X c + 23310 + 12 * (denseFourSets X c).card ∧
    (collisionPairs X c).card ≤ 22644 ∧
    degreeOneTotal X c + 2 * (collisionPairs X c).card ≤ 46620 ∧
    21978 ≤ phiTotal X c + 2 * (22644 - (collisionPairs X c).card) +
      12 * (denseFourSets X c).card + doublePairTotal X c := by
  obtain ⟨shadow, vertex, cap⟩ := no_rainbow_raw_budget X c hX edges no
  exact ⟨shadow, vertex, cap, degreeOne_add_two_collisions_le X c hX edges,
    phi_lower_bound X c hX edges⟩

end W08NoRainbowGraph
/- END frozen module NoRainbowGraphBudget -/

/- BEGIN frozen module FourCycleLabels; SHA256 adfa7876ecb1f1e9913894b1c5326e34faa7646dca76e446aee9be29776df4fe -/
/-
Finite-set bridge from four adjacent triangles to four distinct ring vertices.
The abstract cycle consists of two-element sets after deleting a common apex.
No radius, geometric classification, or cardinal bound is assumed here.
Complete source candidate, UNCOMPILED.
-/

namespace W08FourCycleLabels
open Finset

variable {α : Type*} [DecidableEq α]

omit [DecidableEq α] in
lemma separated_ne {S T : Finset α} (h : Disjoint S T)
    {x y : α} (hx : x ∈ S) (hy : y ∈ T) : x ≠ y := by
  rintro rfl
  exact (disjoint_left.mp h) hx hy

lemma pair_eq_of_card_two {S : Finset α} (hS : S.card = 2)
    {x y : α} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
    S = {x, y} := by
  have hsub : ({x, y} : Finset α) ⊆ S := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact hx
    · rw [mem_singleton.mp hz]
      exact hy
  apply (eq_of_subset_of_card_le hsub ?_).symm
  rw [hS, card_pair hne]

theorem four_cycle_labels (E0 E1 E2 E3 : Finset α)
    (c0 : E0.card = 2) (c1 : E1.card = 2)
    (c2 : E2.card = 2) (c3 : E3.card = 2)
    (d02 : Disjoint E0 E2) (d13 : Disjoint E1 E3)
    (n01 : (E0 ∩ E1).Nonempty) (n12 : (E1 ∩ E2).Nonempty)
    (n23 : (E2 ∩ E3).Nonempty) (n30 : (E3 ∩ E0).Nonempty) :
    ∃ b0 b1 b2 b3 : α,
      b0 ≠ b1 ∧ b0 ≠ b2 ∧ b0 ≠ b3 ∧
      b1 ≠ b2 ∧ b1 ≠ b3 ∧ b2 ≠ b3 ∧
      E0 = {b0, b1} ∧ E1 = {b1, b2} ∧
      E2 = {b2, b3} ∧ E3 = {b3, b0} := by
  obtain ⟨b1, hb1⟩ := n01
  obtain ⟨b2, hb2⟩ := n12
  obtain ⟨b3, hb3⟩ := n23
  obtain ⟨b0, hb0⟩ := n30
  obtain ⟨b10, b11⟩ := mem_inter.mp hb1
  obtain ⟨b21, b22⟩ := mem_inter.mp hb2
  obtain ⟨b32, b33⟩ := mem_inter.mp hb3
  obtain ⟨b03, b00⟩ := mem_inter.mp hb0
  have e01 : b0 ≠ b1 := separated_ne d13.symm b03 b11
  have e02 : b0 ≠ b2 := separated_ne d02 b00 b22
  have e03 : b0 ≠ b3 := separated_ne d02 b00 b32
  have e12 : b1 ≠ b2 := separated_ne d02 b10 b22
  have e13 : b1 ≠ b3 := separated_ne d13 b11 b33
  have e23 : b2 ≠ b3 := separated_ne d13 b21 b33
  exact ⟨b0, b1, b2, b3, e01, e02, e03, e12, e13, e23,
    pair_eq_of_card_two c0 b00 b10 e01,
    pair_eq_of_card_two c1 b11 b21 e12,
    pair_eq_of_card_two c2 b22 b32 e23,
    pair_eq_of_card_two c3 b33 b03 e03.symm⟩

lemma erase_inter_eq (a : α) (S T : Finset α) :
    S.erase a ∩ T.erase a = (S ∩ T).erase a := by
  ext x
  simp only [mem_inter, mem_erase]
  tauto

lemma erase_adjacent_nonempty {a : α} {S T : Finset α}
    (haS : a ∈ S) (haT : a ∈ T) (hcard : (S ∩ T).card = 2) :
    (S.erase a ∩ T.erase a).Nonempty := by
  apply card_pos.mp
  rw [erase_inter_eq, card_erase_of_mem (mem_inter.mpr ⟨haS, haT⟩), hcard]
  decide

lemma erase_opposite_disjoint {a : α} {S T : Finset α}
    (cS : S.card = 3) (cT : T.card = 3)
    (haS : a ∈ S) (haT : a ∈ T)
    (hne : S ≠ T) (hnot : (S ∩ T).card ≠ 2) :
    Disjoint (S.erase a) (T.erase a) := by
  have hpos : 0 < (S ∩ T).card := card_pos.mpr ⟨a, mem_inter.mpr ⟨haS, haT⟩⟩
  have hle := card_le_card (inter_subset_left (s₁ := S) (s₂ := T))
  have hlt : (S ∩ T).card < 3 := by
    by_contra hn
    have hge : 3 ≤ (S ∩ T).card := by omega
    have hS : S ∩ T = S := eq_of_subset_of_card_le inter_subset_left (by omega)
    have hT : S ∩ T = T := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact hne (hS.symm.trans hT)
  have hone : (S ∩ T).card = 1 := by omega
  have hzero : (S.erase a ∩ T.erase a).card = 0 := by
    rw [erase_inter_eq, card_erase_of_mem (mem_inter.mpr ⟨haS, haT⟩), hone]
  exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hzero)

theorem triangle_cycle_labels (a : α) (T0 T1 T2 T3 : Finset α)
    (c0 : T0.card = 3) (c1 : T1.card = 3)
    (c2 : T2.card = 3) (c3 : T3.card = 3)
    (a0 : a ∈ T0) (a1 : a ∈ T1) (a2 : a ∈ T2) (a3 : a ∈ T3)
    (d02 : T0 ≠ T2) (d13 : T1 ≠ T3)
    (i02 : (T0 ∩ T2).card ≠ 2) (i13 : (T1 ∩ T3).card ≠ 2)
    (i01 : (T0 ∩ T1).card = 2) (i12 : (T1 ∩ T2).card = 2)
    (i23 : (T2 ∩ T3).card = 2) (i30 : (T3 ∩ T0).card = 2) :
    ∃ b0 b1 b2 b3 : α,
      a ≠ b0 ∧ a ≠ b1 ∧ a ≠ b2 ∧ a ≠ b3 ∧
      b0 ≠ b1 ∧ b0 ≠ b2 ∧ b0 ≠ b3 ∧
      b1 ≠ b2 ∧ b1 ≠ b3 ∧ b2 ≠ b3 ∧
      T0 = {a, b0, b1} ∧ T1 = {a, b1, b2} ∧
      T2 = {a, b2, b3} ∧ T3 = {a, b3, b0} := by
  have e0 : (T0.erase a).card = 2 := by rw [card_erase_of_mem a0, c0]
  have e1 : (T1.erase a).card = 2 := by rw [card_erase_of_mem a1, c1]
  have e2 : (T2.erase a).card = 2 := by rw [card_erase_of_mem a2, c2]
  have e3 : (T3.erase a).card = 2 := by rw [card_erase_of_mem a3, c3]
  obtain ⟨b0, b1, b2, b3, n01, n02, n03, n12, n13, n23, h0, h1, h2, h3⟩ :=
    four_cycle_labels (T0.erase a) (T1.erase a) (T2.erase a) (T3.erase a)
      e0 e1 e2 e3
      (erase_opposite_disjoint c0 c2 a0 a2 d02 i02)
      (erase_opposite_disjoint c1 c3 a1 a3 d13 i13)
      (erase_adjacent_nonempty a0 a1 i01) (erase_adjacent_nonempty a1 a2 i12)
      (erase_adjacent_nonempty a2 a3 i23) (erase_adjacent_nonempty a3 a0 i30)
  have b0m : b0 ∈ T0.erase a := by rw [h0]; simp
  have b1m : b1 ∈ T0.erase a := by rw [h0]; simp
  have b2m : b2 ∈ T2.erase a := by rw [h2]; simp
  have b3m : b3 ∈ T2.erase a := by rw [h2]; simp
  refine ⟨b0, b1, b2, b3, (mem_erase.mp b0m).1.symm,
    (mem_erase.mp b1m).1.symm, (mem_erase.mp b2m).1.symm,
    (mem_erase.mp b3m).1.symm, n01, n02, n03, n12, n13, n23, ?_, ?_, ?_, ?_⟩
  · exact (insert_erase a0).symm.trans (congrArg (insert a) h0)
  · exact (insert_erase a1).symm.trans (congrArg (insert a) h1)
  · exact (insert_erase a2).symm.trans (congrArg (insert a) h2)
  · exact (insert_erase a3).symm.trans (congrArg (insert a) h3)

end W08FourCycleLabels
/- END frozen module FourCycleLabels -/

/- BEGIN frozen module ComplementaryPairs; SHA256 7a4ba9040d04d37236144b64a178bbc4040d5c74d6d0a7eedfa1c44cd99e6f2b -/
/-
Finite fiber bound for the four-cycle continuation.

On a four-set there are six ordered complementary two-set partitions.
If one complementary pair has equal weight, that pair and its reversal
exclude two choices, leaving at most four unequal-weight ordered pairs.

The weight is arbitrary. The geometric application uses the sum of the two
point vectors. The existence and interpretation of the geometric witness
must be proved separately; this file does not assume a desired cardinal
bound or a desired Erdős theorem.

Complete proof candidate, UNCOMPILED in this workspace.
-/

namespace W08ComplementaryPairs
open Finset
open scoped Classical

variable {α β : Type*} [DecidableEq α]

noncomputable def equalSides (Q : Finset α) (weight : Finset α → β) :
    Finset (Finset α) := by
  classical
  exact (Q.powersetCard 2).filter fun B => weight B = weight (Q \ B)

noncomputable def unequalSides (Q : Finset α) (weight : Finset α → β) :
    Finset (Finset α) := by
  classical
  exact (Q.powersetCard 2).filter fun B => weight B ≠ weight (Q \ B)

noncomputable def orderedUnequalPairs (Q : Finset α) (weight : Finset α → β) :
    Finset (Finset α × Finset α) := by
  classical
  exact ((Q.powersetCard 2) ×ˢ (Q.powersetCard 2)).filter fun p =>
    p.1 ∩ p.2 = ∅ ∧ p.1 ∪ p.2 = Q ∧ weight p.1 ≠ weight p.2

lemma complement_twice {Q B : Finset α} (hB : B ⊆ Q) :
    Q \ (Q \ B) = B := by
  classical
  ext x
  simp only [mem_sdiff]
  constructor
  · intro hx
    by_contra hn
    exact hx.2 ⟨hx.1, hn⟩
  · intro hx
    exact ⟨hB hx, fun hy => hy.2 hx⟩

lemma complement_card_two {Q B : Finset α}
    (hQ : Q.card = 4) (hB : B ∈ Q.powersetCard 2) :
    Q \ B ∈ Q.powersetCard 2 := by
  obtain ⟨hBQ, hB2⟩ := mem_powersetCard.mp hB
  refine mem_powersetCard.mpr ⟨sdiff_subset, ?_⟩
  rw [card_sdiff_of_subset hBQ, hQ, hB2]

lemma side_ne_complement {Q B : Finset α} (hB : B.card = 2) :
    B ≠ Q \ B := by
  intro heq
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < B.card by omega)
  have hx' : x ∈ Q \ B := by rw [← heq]; exact hx
  exact (mem_sdiff.mp hx').2 hx

lemma complement_of_partition {Q B C : Finset α}
    (hdis : B ∩ C = ∅) (hun : B ∪ C = Q) :
    C = Q \ B := by
  classical
  have apart : ∀ x, x ∈ B → x ∈ C → False := by
    intro x hxB hxC
    have hx : x ∈ B ∩ C := mem_inter.mpr ⟨hxB, hxC⟩
    rw [hdis] at hx
    simp at hx
  ext x
  constructor
  · intro hx
    apply mem_sdiff.mpr
    constructor
    · rw [← hun]
      exact mem_union_right _ hx
    · exact fun hxB => apart x hxB hx
  · intro hx
    obtain ⟨hxQ, hxB⟩ := mem_sdiff.mp hx
    rw [← hun] at hxQ
    exact (mem_union.mp hxQ).resolve_left hxB

theorem unequalSides_card_le_four (Q : Finset α) (weight : Finset α → β)
    (hQ : Q.card = 4)
    (witness : ∃ B ∈ Q.powersetCard 2, weight B = weight (Q \ B)) :
    (unequalSides Q weight).card ≤ 4 := by
  classical
  obtain ⟨B, hB, hweight⟩ := witness
  have hC := complement_card_two hQ hB
  have hBQ := (mem_powersetCard.mp hB).1
  have hB2 := (mem_powersetCard.mp hB).2
  have hBC : B ≠ Q \ B := side_ne_complement hB2
  have hBeq : B ∈ equalSides Q weight :=
    mem_filter.mpr ⟨hB, hweight⟩
  have hCeq : Q \ B ∈ equalSides Q weight := by
    apply mem_filter.mpr
    refine ⟨hC, ?_⟩
    rw [complement_twice hBQ]
    exact hweight.symm
  have hpair : ({B, Q \ B} : Finset (Finset α)) ⊆ equalSides Q weight := by
    intro C hC'
    rcases mem_insert.mp hC' with rfl | hC'
    · exact hBeq
    · rw [mem_singleton.mp hC']
      exact hCeq
  have hlow := card_le_card hpair
  rw [card_pair hBC] at hlow
  have htotal : (Q.powersetCard 2).card = 6 := by
    rw [card_powersetCard, hQ]
    decide
  have hsplit : (equalSides Q weight).card + (unequalSides Q weight).card = 6 := by
    simpa only [equalSides, unequalSides, ne_eq, htotal] using
      (card_filter_add_card_filter_not (s := Q.powersetCard 2)
        (fun C => weight C = weight (Q \ C)))
  omega

theorem orderedUnequalPairs_card_le_four (Q : Finset α) (weight : Finset α → β)
    (hQ : Q.card = 4)
    (witness : ∃ B ∈ Q.powersetCard 2, weight B = weight (Q \ B)) :
    (orderedUnequalPairs Q weight).card ≤ 4 := by
  classical
  apply le_trans ?_ (unequalSides_card_le_four Q weight hQ witness)
  apply card_le_card_of_injOn (fun p : Finset α × Finset α => p.1)
  · intro p hp
    obtain ⟨hprod, hdis, hun, hweight⟩ := mem_filter.mp hp
    apply mem_filter.mpr
    refine ⟨(mem_product.mp hprod).1, ?_⟩
    rw [← complement_of_partition hdis hun]
    exact hweight
  · intro p hp q hq heq
    obtain ⟨_, hpdis, hpun, _⟩ := mem_filter.mp hp
    obtain ⟨_, hqdis, hqun, _⟩ := mem_filter.mp hq
    apply Prod.ext heq
    calc
      p.2 = Q \ p.1 := complement_of_partition hpdis hpun
      _ = Q \ q.1 := congrArg (fun B => Q \ B) heq
      _ = q.2 := (complement_of_partition hqdis hqun).symm

end W08ComplementaryPairs
/- END frozen module ComplementaryPairs -/

/- BEGIN frozen module FourCycleFiberCount; SHA256 c4f6c8b621e82bd32d2a117d7023d9ff6948c487bed553508973a5c72411b0b4 -/
/-
Actual finite fiber counting for the four-cycle correction.

A flag is an apex and an ordered pair of triangles. Removing the apex gives
an ordered complementary two-set partition of a four-set. The geometric
application must establish the pointwise `Admissible` fields: unequal sums
on the two opposite boundary edges and an equal-sum diagonal partition.
This module proves the cardinal bound from those pointwise data; it does
not assume a cardinal inequality or claim to finish the geometric bridge.

Complete proof candidate, UNCOMPILED in this workspace.
-/

namespace W08FourCycleFiberCount
open Finset
open scoped Classical
open W08ComplementaryPairs

variable {α β : Type*} [DecidableEq α]

private lemma card_filter_product {γ δ : Type*} (S : Finset γ) (T : Finset δ)
    (P : γ → δ → Prop) [∀ u v, Decidable (P u v)] :
    ((S ×ˢ T).filter (fun z => P z.1 z.2)).card =
      ∑ u ∈ S, (T.filter (P u)).card := by
  rw [card_filter, sum_product]
  simp only [card_filter]

abbrev Flag (α : Type*) := α × (Finset α × Finset α)

def ring (f : Flag α) : Finset α := (f.2.1 ∪ f.2.2).erase f.1

noncomputable def keys (X : Finset α) (C : Finset (Finset α)) :
    Finset (Finset α × α) := by
  classical
  exact (C ×ˢ X).filter fun qa => qa.2 ∉ qa.1

/-- Pointwise geometric interfaces, not assumptions about total cardinality. -/
structure Admissible (X : Finset α) (C : Finset (Finset α))
    (weight : Finset α → β) (f : Flag α) : Prop where
  apex_mem : f.1 ∈ X
  left_apex : f.1 ∈ f.2.1
  right_apex : f.1 ∈ f.2.2
  ring_mem : ring f ∈ C
  pair_mem : (f.2.1.erase f.1, f.2.2.erase f.1) ∈
    orderedUnequalPairs (ring f) weight
  equal_witness : ∃ B ∈ (ring f).powersetCard 2,
    weight B = weight (ring f \ B)

lemma keys_card (X : Finset α) (C : Finset (Finset α))
    (hC : C ⊆ X.powersetCard 4) :
    (keys X C).card = (X.card - 4) * C.card := by
  classical
  change ((C ×ˢ X).filter (fun qa => qa.2 ∉ qa.1)).card = _
  rw [card_filter_product C X (fun Q a => a ∉ Q)]
  have each (Q : Finset α) (hQ : Q ∈ C) :
      (X.filter (fun a => a ∉ Q)).card = X.card - 4 := by
    obtain ⟨hQX, hQ4⟩ := mem_powersetCard.mp (hC hQ)
    have heq : X.filter (fun a => a ∉ Q) = X \ Q := by
      ext a
      simp only [mem_filter, mem_sdiff]
    rw [heq, card_sdiff_of_subset hQX, hQ4]
  rw [sum_congr rfl each, sum_const, smul_eq_mul, mul_comm]

theorem card_le_four_times_keys (X : Finset α) (C : Finset (Finset α))
    (weight : Finset α → β) (F : Finset (Flag α))
    (hC : C ⊆ X.powersetCard 4)
    (data : ∀ f ∈ F, Admissible X C weight f) :
    F.card ≤ 4 * (keys X C).card := by
  classical
  let key : Flag α → Finset α × α := fun f => (ring f, f.1)
  have maps : ∀ f ∈ F, key f ∈ keys X C := by
    intro f hf
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨(data f hf).ring_mem, (data f hf).apex_mem⟩, ?_⟩
    simp [key, ring]
  have fiber_bound (qa : Finset α × α) (hqa : qa ∈ keys X C) :
      (F.filter (fun f => key f = qa)).card ≤ 4 := by
    by_cases hempty : F.filter (fun f => key f = qa) = ∅
    · rw [hempty, card_empty]
      omega
    obtain ⟨f0, hf0⟩ := nonempty_iff_ne_empty.mpr hempty
    obtain ⟨hf0F, hf0key⟩ := mem_filter.mp hf0
    have hQ0 : ring f0 = qa.1 := congrArg Prod.fst hf0key
    have hQ : qa.1 ∈ C := (mem_product.mp (mem_filter.mp hqa).1).1
    have hQ4 : qa.1.card = 4 := (mem_powersetCard.mp (hC hQ)).2
    have witness : ∃ B ∈ qa.1.powersetCard 2,
        weight B = weight (qa.1 \ B) := by
      simpa only [hQ0] using (data f0 hf0F).equal_witness
    apply le_trans ?_ (orderedUnequalPairs_card_le_four qa.1 weight hQ4 witness)
    apply card_le_card_of_injOn
      (fun f : Flag α => (f.2.1.erase f.1, f.2.2.erase f.1))
    · intro f hf
      obtain ⟨hfF, hfkey⟩ := mem_filter.mp hf
      have hQf : ring f = qa.1 := congrArg Prod.fst hfkey
      change (f.2.1.erase f.1, f.2.2.erase f.1) ∈ orderedUnequalPairs qa.1 weight
      rw [← hQf]
      exact (data f hfF).pair_mem
    · intro f hf g hg heq
      obtain ⟨hfF, hfkey⟩ := mem_filter.mp hf
      obtain ⟨hgF, hgkey⟩ := mem_filter.mp hg
      have hapex : f.1 = g.1 :=
        (congrArg Prod.snd hfkey).trans (congrArg Prod.snd hgkey).symm
      have hleft := congrArg Prod.fst heq
      have hright := congrArg Prod.snd heq
      apply Prod.ext hapex
      apply Prod.ext
      · exact (insert_erase (data f hfF).left_apex).symm.trans
          ((congrArg₂ (fun a s => insert a s) hapex hleft).trans
            (insert_erase (data g hgF).left_apex))
      · exact (insert_erase (data f hfF).right_apex).symm.trans
          ((congrArg₂ (fun a s => insert a s) hapex hright).trans
            (insert_erase (data g hgF).right_apex))
  calc
    F.card = ∑ qa ∈ keys X C, (F.filter (fun f => key f = qa)).card :=
      card_eq_sum_card_fiberwise maps
    _ ≤ ∑ qa ∈ keys X C, 4 := sum_le_sum fiber_bound
    _ = 4 * (keys X C).card := by
      rw [sum_const, smul_eq_mul, mul_comm]

theorem card_le_four_times_complements (X : Finset α) (C : Finset (Finset α))
    (weight : Finset α → β) (F : Finset (Flag α))
    (hC : C ⊆ X.powersetCard 4)
    (data : ∀ f ∈ F, Admissible X C weight f) :
    F.card ≤ 4 * (X.card - 4) * C.card := by
  have h := card_le_four_times_keys X C weight F hC data
  rw [keys_card X C hC] at h
  simpa only [Nat.mul_assoc] using h

theorem card_le_132 (X : Finset α) (C : Finset (Finset α))
    (weight : Finset α → β) (F : Finset (Flag α))
    (hX : X.card = 37) (hC : C ⊆ X.powersetCard 4)
    (data : ∀ f ∈ F, Admissible X C weight f) :
    F.card ≤ 132 * C.card := by
  have h := card_le_four_times_complements X C weight F hC data
  norm_num only [hX] at h
  exact h

end W08FourCycleFiberCount
/- END frozen module FourCycleFiberCount -/

/- BEGIN frozen module FourCycleGeometry; SHA256 7120ea9003c37268b790f040f008abae2c8f655b2dee3618dfe55986a3d53314 -/
/-
# Actual equal-radius fan four-cycles and their two-pair ring geometry

Complete intended local proof source, UNCOMPILED. No Lean runtime or checker is
available in this workspace. No declaration here is an accepted catalog proof.

All geometric predicates and the two central-reflection inputs are the actual
ones from the authorized fork's R1 reduction at commit
9022c04362ddea54f83818720ab39cf3251986c7, Git blob
e23a6b8d42c153db20905ce35cf8bcd7a39c7c1f:
  Erdos827Fan.chord_sum
  Erdos827Fan.third_face_forces_fourth
  Erdos827Fan.radius_coloring

The original R1 credits @ivillar and @Genbox for fixed-chord/radius coloring.
The small `four_not_on_one` proof below reproduces R1's private helper in this
new namespace. The remaining arguments are the present local continuation.

The first main lemma starts from five distinct actual points and four actual
OnCircleOfRadius fan faces. A parallelogram identity or two-pair assertion is
not an input to that lemma. The separate parallelogram lemmas expose reusable
geometric intermediate results. The final certificate composes all of them.
-/

namespace W08FourCycleGeometry
open Finset EuclideanGeometry Erdos827
open scoped Classical

/-- Exact local copy of the original private R1 four-point exclusion. -/
lemma four_not_on_one {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {a b c d : ℝ²} (m : ({a,b,c,d} : Finset ℝ²) ⊆ X)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (o : ℝ²) (r : ℝ) (ao : dist a o = r) (bo : dist b o = r)
    (co : dist c o = r) (do' : dist d o = r) : False := by
  apply gp.2 (({a,b,c,d} : Finset ℝ²) : Set ℝ²) m
  · simp [ab,ac,ad,bc,bd,cd]
  · refine ⟨o,r,?_⟩
    intro x hx
    simp only [mem_coe, mem_insert, mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> assumption

/-- Reflecting both the point and center preserves distance. -/
lemma half_turn_dist (k x o : ℝ²) :
    dist (k - x) (k - o) = dist x o := by
  rw [dist_comm x o, dist_eq_norm, dist_eq_norm]
  congr 1
  abel

/-- The actual circle predicate is preserved by a half-turn of the point set. -/
lemma onCircle_half_turn {T : Finset ℝ²} {r : ℝ}
    (k : ℝ²) (h : OnCircleOfRadius T r) :
    OnCircleOfRadius (T.image (fun x => k - x)) r := by
  obtain ⟨o, ho⟩ := h
  refine ⟨k - o, ?_⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  exact (half_turn_dist k x o).trans (ho x hx)

/-- In the labeling `a+d=b+c`, reflection pairs faces `abc` and `bcd`. -/
lemma parallelogram_first_pair {a b c d : ℝ²}
    (para : a + d = b + c) {r : ℝ}
    (abc : OnCircleOfRadius {a,b,c} r) :
    OnCircleOfRadius {b,c,d} r := by
  have ha : a + d - a = d := by abel
  have hb : a + d - b = c := by rw [para]; abel
  have hc : a + d - c = b := by rw [para]; abel
  have himage : ({a,b,c} : Finset ℝ²).image (fun x => a + d - x) = {b,c,d} := by
    rw [image_insert, image_insert, image_singleton, ha, hb, hc]
    ext x
    simp only [mem_insert, mem_singleton]
    tauto
  rw [← himage]
  exact onCircle_half_turn (a + d) abc

/-- In the same labeling, reflection pairs faces `abd` and `acd`. -/
lemma parallelogram_second_pair {a b c d : ℝ²}
    (para : a + d = b + c) {r : ℝ}
    (abd : OnCircleOfRadius {a,b,d} r) :
    OnCircleOfRadius {a,c,d} r := by
  have ha : a + d - a = d := by abel
  have hb : a + d - b = c := by rw [para]; abel
  have hd : a + d - d = a := by abel
  have himage : ({a,b,d} : Finset ℝ²).image (fun x => a + d - x) = {a,c,d} := by
    rw [image_insert, image_insert, image_singleton, ha, hb, hd]
    ext x
    simp only [mem_insert, mem_singleton]
    tauto
  rw [← himage]
  exact onCircle_half_turn (a + d) abd

/-- A general-position parallelogram cannot have three equal-radius faces.
This uses the actual center identity, with no circumradius/area formula. -/
theorem parallelogram_not_three_equal {X : Finset ℝ²}
    (gp : InGeneralPosition (X : Set ℝ²))
    {a b c d : ℝ²} (m : ({a,b,c,d} : Finset ℝ²) ⊆ X)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (para : a + d = b + c) {r : ℝ}
    (abc : OnCircleOfRadius {a,b,c} r)
    (abd : OnCircleOfRadius {a,b,d} r)
    (acd : OnCircleOfRadius {a,c,d} r) : False := by
  obtain ⟨o, ho⟩ := abc
  obtain ⟨p, hp⟩ := abd
  obtain ⟨q, hq⟩ := acd
  have ao := ho a (by simp)
  have bo := ho b (by simp)
  have co := ho c (by simp)
  have ap := hp a (by simp)
  have bp := hp b (by simp)
  have dp := hp d (by simp)
  have aq := hq a (by simp)
  have cq := hq c (by simp)
  have dq := hq d (by simp)
  have distinct := four_not_on_one gp m ab ac ad bc bd cd
  have op : o ≠ p := by
    intro h
    exact distinct o r ao bo co (by simpa only [h] using dp)
  have oq : o ≠ q := by
    intro h
    exact distinct o r ao bo co (by simpa only [h] using dq)
  have pq : p ≠ q := by
    intro h
    exact distinct p r ap bp (by simpa only [h] using cq) dp
  have center_identity :=
    (Erdos827Fan.third_face_forces_fourth ab ac ad op oq pq
      ao bo co ap bp dp aq cq dq).1
  have oa : o = a := by
    ext i
    have h := congrArg (fun z : ℝ² => z i) center_identity
    have k := congrArg (fun z : ℝ² => z i) para
    change d i = a i + b i + c i - (o i + o i) at h
    change a i + d i = b i + c i at k
    linarith
  have rzero : r = 0 := by
    rw [oa, dist_self] at ao
    exact ao.symm
  have ba : b = a := dist_eq_zero.mp (by simpa only [oa, rzero] using bo)
  exact ab ba.symm

/-- Every general-position parallelogram has exactly two distinct face radii,
each attained on the indicated pair of opposite faces. Existence comes from
the original actual radius coloring; neither radius is supplied as a premise. -/
theorem parallelogram_radius_pairs {X : Finset ℝ²}
    (gp : InGeneralPosition (X : Set ℝ²))
    {a b c d : ℝ²} (m : ({a,b,c,d} : Finset ℝ²) ⊆ X)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (para : a + d = b + c) :
    ∃ r s : ℝ, r ≠ s ∧
      OnCircleOfRadius {a,b,c} r ∧ OnCircleOfRadius {b,c,d} r ∧
      OnCircleOfRadius {a,b,d} s ∧ OnCircleOfRadius {a,c,d} s := by
  obtain ⟨col, track, _⟩ := Erdos827Fan.radius_coloring X gp
  have ha : a ∈ X := m (by simp)
  have hb : b ∈ X := m (by simp)
  have hc : c ∈ X := m (by simp)
  have hd : d ∈ X := m (by simp)
  have sabc : ({a,b,c} : Finset ℝ²) ⊆ X :=
    insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))
  have sabd : ({a,b,d} : Finset ℝ²) ⊆ X :=
    insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hd))
  have nABC : ({a,b,c} : Finset ℝ²).card = 3 := by simp [ab, ac, bc]
  have nABD : ({a,b,d} : Finset ℝ²).card = 3 := by simp [ab, ad, bd]
  have hABC : OnCircleOfRadius {a,b,c} (col {a,b,c}) :=
    (track {a,b,c} sabc nABC (col {a,b,c})).mp rfl
  have hABD : OnCircleOfRadius {a,b,d} (col {a,b,d}) :=
    (track {a,b,d} sabd nABD (col {a,b,d})).mp rfl
  have hBCD := parallelogram_first_pair para hABC
  have hACD := parallelogram_second_pair para hABD
  refine ⟨col {a,b,c}, col {a,b,d}, ?_, hABC, hBCD, hABD, hACD⟩
  intro h
  exact parallelogram_not_three_equal gp m ab ac ad bc bd cd para hABC
    (by simpa only [h] using hABD) (by simpa only [h] using hACD)

/-- Four consecutive equal-radius fan faces force an actual parallelogram on
the four ring vertices. The assumptions are actual GP, membership, distinctness,
and circle-radius predicates; the center identities are derived internally. -/
theorem four_cycle_parallelogram {X : Finset ℝ²}
    (gp : InGeneralPosition (X : Set ℝ²))
    {a b c d e : ℝ²} (m : ({a,b,c,d,e} : Finset ℝ²) ⊆ X)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e)
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e)
    (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e)
    {r : ℝ} (abc : OnCircleOfRadius {a,b,c} r)
    (acd : OnCircleOfRadius {a,c,d} r)
    (ade : OnCircleOfRadius {a,d,e} r)
    (aeb : OnCircleOfRadius {a,e,b} r) :
    b + d = c + e := by
  obtain ⟨o, ho⟩ := abc
  obtain ⟨p, hp⟩ := acd
  obtain ⟨q, hq⟩ := ade
  obtain ⟨s, hs⟩ := aeb
  have ao := ho a (by simp)
  have bo := ho b (by simp)
  have co := ho c (by simp)
  have ap := hp a (by simp)
  have cp := hp c (by simp)
  have dp := hp d (by simp)
  have aq := hq a (by simp)
  have dq := hq d (by simp)
  have eq' := hq e (by simp)
  have as' := hs a (by simp)
  have es := hs e (by simp)
  have bs := hs b (by simp)
  have ha : a ∈ X := m (by simp)
  have hb : b ∈ X := m (by simp)
  have hc : c ∈ X := m (by simp)
  have hd : d ∈ X := m (by simp)
  have he : e ∈ X := m (by simp)
  have mabcd : ({a,b,c,d} : Finset ℝ²) ⊆ X :=
    insert_subset ha (insert_subset hb (insert_subset hc (singleton_subset_iff.mpr hd)))
  have mabce : ({a,b,c,e} : Finset ℝ²) ⊆ X :=
    insert_subset ha (insert_subset hb (insert_subset hc (singleton_subset_iff.mpr he)))
  have macde : ({a,c,d,e} : Finset ℝ²) ⊆ X :=
    insert_subset ha (insert_subset hc (insert_subset hd (singleton_subset_iff.mpr he)))
  have mabde : ({a,b,d,e} : Finset ℝ²) ⊆ X :=
    insert_subset ha (insert_subset hb (insert_subset hd (singleton_subset_iff.mpr he)))
  have op : o ≠ p := by
    intro h
    exact four_not_on_one gp mabcd ab ac ad bc bd cd o r ao bo co
      (by simpa only [h] using dp)
  have os : o ≠ s := by
    intro h
    exact four_not_on_one gp mabce ab ac ae bc be ce o r ao bo co
      (by simpa only [h] using es)
  have pq : p ≠ q := by
    intro h
    exact four_not_on_one gp macde ac ad ae cd ce de p r ap cp dp
      (by simpa only [h] using eq')
  have qs : q ≠ s := by
    intro h
    exact four_not_on_one gp mabde ab ad ae bd be de q r aq
      (by simpa only [h] using bs) dq eq'
  have hAB := Erdos827Fan.chord_sum ab os ao as' bo bs
  have hAC := Erdos827Fan.chord_sum ac op ao ap co cp
  have hAD := Erdos827Fan.chord_sum ad pq ap aq dp dq
  have hAE := Erdos827Fan.chord_sum ae qs aq as' eq' es
  ext i
  have h0 := congrArg (fun z : ℝ² => z i) hAB
  have h1 := congrArg (fun z : ℝ² => z i) hAC
  have h2 := congrArg (fun z : ℝ² => z i) hAD
  have h3 := congrArg (fun z : ℝ² => z i) hAE
  change a i + b i = o i + s i at h0
  change a i + c i = o i + p i at h1
  change a i + d i = p i + q i at h2
  change a i + e i = q i + s i at h3
  change b i + d i = c i + e i
  linarith

/-- The complementary boundary edges have unequal sums, even though the
diagonal complementary pair has equal sums. -/
lemma parallelogram_boundary_sums_ne {b c d e : ℝ²}
    (para : b + d = c + e) (cd : c ≠ d) :
    b + c ≠ d + e := by
  intro h
  apply cd
  ext i
  have p := congrArg (fun z : ℝ² => z i) para
  have q := congrArg (fun z : ℝ² => z i) h
  change b i + d i = c i + e i at p
  change b i + c i = d i + e i at q
  linarith

/-- Actual ring certificate, including both boundary-pair exclusions and the
two distinct face radii. This is intended for the ordered bad-pair fiber map. -/
theorem four_cycle_certificate {X : Finset ℝ²}
    (gp : InGeneralPosition (X : Set ℝ²))
    {a b c d e : ℝ²} (m : ({a,b,c,d,e} : Finset ℝ²) ⊆ X)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e)
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e)
    (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e)
    {r : ℝ} (abc : OnCircleOfRadius {a,b,c} r)
    (acd : OnCircleOfRadius {a,c,d} r)
    (ade : OnCircleOfRadius {a,d,e} r)
    (aeb : OnCircleOfRadius {a,e,b} r) :
    b + d = c + e ∧ b + c ≠ d + e ∧ c + d ≠ e + b ∧
      ∃ u v : ℝ, u ≠ v ∧
        OnCircleOfRadius {b,c,e} u ∧ OnCircleOfRadius {c,e,d} u ∧
        OnCircleOfRadius {b,c,d} v ∧ OnCircleOfRadius {b,e,d} v := by
  have para := four_cycle_parallelogram gp m ab ac ad ae bc bd be cd ce de
    abc acd ade aeb
  have first := parallelogram_boundary_sums_ne para cd
  have para' : c + e = d + b := by simpa only [add_comm b d] using para.symm
  have second := parallelogram_boundary_sums_ne para' de
  have ring : ({b,c,e,d} : Finset ℝ²) ⊆ X := by
    intro x hx
    apply m
    simp only [mem_insert, mem_singleton] at hx ⊢
    tauto
  refine ⟨para, first, second, ?_⟩
  exact parallelogram_radius_pairs gp ring bc be bd ce cd de.symm para

end W08FourCycleGeometry
/- END frozen module FourCycleGeometry -/

/- BEGIN frozen module FourFaceClassification; SHA256 48c7c41893b578ac7f6f205db0d7dddaf9a7b22c82d171d22226039d59ff0334 -/
/-
Exact finite four-color classification and summed collision identities.
Complete proof source, UNCOMPILED in this workspace.

The assumptions are equality closure of three distinct faces, not the desired
arithmetic identities. The geometric source of this closure is complete_block;
see GeometricFaceClosure.lean and COLLISION_INTEGRATION.md.

No admission, added axiom, native_decide, or kernel-verification claim.
-/
namespace W08FourFaces
open Finset
open scoped Classical

variable {β : Type*} [DecidableEq β]

/-- Ordered distinct index pairs with equal colors. -/
def equalPairs (f : Fin 4 → β) : Finset (Fin 4 × Fin 4) :=
  (univ ×ˢ univ).filter (fun ij => ij.1 ≠ ij.2 ∧ f ij.1 = f ij.2)

def pairCount (f : Fin 4 → β) : ℕ := (equalPairs f).card

abbrev HasCollision (f : Fin 4 → β) : Prop :=
  f 0 = f 1 ∨ f 0 = f 2 ∨ f 0 = f 3 ∨
  f 1 = f 2 ∨ f 1 = f 3 ∨ f 2 = f 3

/-- Exactly two color classes, each containing two indices. -/
abbrev TwoPairs (f : Fin 4 → β) : Prop :=
  (f 0 = f 1 ∧ f 2 = f 3 ∧ f 0 ≠ f 2) ∨
  (f 0 = f 2 ∧ f 1 = f 3 ∧ f 0 ≠ f 1) ∨
  (f 0 = f 3 ∧ f 1 = f 2 ∧ f 0 ≠ f 1)

abbrev AllFour (f : Fin 4 → β) : Prop :=
  f 0 = f 1 ∧ f 0 = f 2 ∧ f 0 = f 3

/-- Any three equal colors force the fourth. -/
abbrev NoThreeOne (f : Fin 4 → β) : Prop :=
  (f 0 = f 1 → f 0 = f 2 → f 0 = f 3) ∧
  (f 0 = f 1 → f 0 = f 3 → f 0 = f 2) ∧
  (f 0 = f 2 → f 0 = f 3 → f 0 = f 1) ∧
  (f 1 = f 2 → f 1 = f 3 → f 1 = f 0)

omit [DecidableEq β] in
theorem hasCollision_iff_not_injective (f : Fin 4 → β) :
    HasCollision f ↔ ¬ Function.Injective f := by
  classical
  constructor
  · intro h hi
    rcases h with h | h | h | h | h | h
    all_goals
      have hindices := congrArg Fin.val (hi h)
      norm_num at hindices
  · intro hn
    by_contra hno
    apply hn
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [HasCollision, eq_comm]

omit [DecidableEq β] in
theorem allFour_iff_constant (f : Fin 4 → β) :
    AllFour f ↔ ∀ i, f i = f 0 := by
  constructor
  · rintro ⟨h01, h02, h03⟩ i
    fin_cases i <;> simp_all
  · intro h
    exact ⟨(h 1).symm, (h 2).symm, (h 3).symm⟩

/- Exact classification of the four actual finite index colors.
The forbidden (3,1) pattern is ruled out by NoThreeOne, not assumed away
as an arithmetic bound. -/
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem four_color_classification (f : Fin 4 → β) (h : NoThreeOne f) :
    pairCount f =
      2 * (if HasCollision f then 1 else 0) +
      2 * (if TwoPairs f then 1 else 0) +
      10 * (if AllFour f then 1 else 0) ∧
    (6 ≤ pairCount f ↔ AllFour f) ∧
    (pairCount f = 4 ↔ TwoPairs f) ∧
    (0 < pairCount f ↔ HasCollision f) := by
  have table : ∀ a b c d : Fin 4,
      let g : Fin 4 → Fin 4 := ![a,b,c,d]
      NoThreeOne g →
        pairCount g =
          2 * (if HasCollision g then 1 else 0) +
          2 * (if TwoPairs g then 1 else 0) +
          10 * (if AllFour g then 1 else 0) ∧
        (6 ≤ pairCount g ↔ AllFour g) ∧
        (pairCount g = 4 ↔ TwoPairs g) ∧
        (0 < pairCount g ↔ HasCollision g) := by
    decide
  let rank (x : β) : Fin 4 :=
    if x = f 0 then 0 else if x = f 1 then 1 else if x = f 2 then 2 else 3
  let g : Fin 4 → Fin 4 := fun i => rank (f i)
  have lift (i : Fin 4) : f (g i) = f i := by
    dsimp only [g, rank]
    split_ifs with h0 h1 h2
    · exact h0.symm
    · exact h1.symm
    · exact h2.symm
    · fin_cases i
      · exact False.elim (h0 rfl)
      · exact False.elim (h1 rfl)
      · exact False.elim (h2 rfl)
      · rfl
  have eqv (i j : Fin 4) : g i = g j ↔ f i = f j := by
    constructor
    · intro e
      exact (lift i).symm.trans ((congrArg f e).trans (lift j))
    · exact congrArg rank
  have vector_eq : (![g 0, g 1, g 2, g 3] : Fin 4 → Fin 4) = g := by
    funext i
    fin_cases i <;> rfl
  have no_three : NoThreeOne g := by
    simpa only [NoThreeOne, eqv] using h
  have checked := table (g 0) (g 1) (g 2) (g 3)
  dsimp only at checked
  rw [vector_eq] at checked
  have result := checked no_three
  have count : pairCount g = pairCount f := by
    unfold pairCount
    apply congrArg Finset.card
    ext ij
    simp only [equalPairs, mem_filter, eqv]
  simpa only [count, HasCollision, TwoPairs, AllFour, ne_eq, eqv] using result

/-- Sum the exact local classification over any finite family of four-faces.
All counts are defined by finite color predicates. -/
theorem indexed_collision_identity {ι : Type*} [DecidableEq ι]
    (Qs : Finset ι) (color : ι → Fin 4 → β)
    (closed : ∀ Q ∈ Qs, NoThreeOne (color Q)) :
    (∑ Q ∈ Qs, pairCount (color Q)) =
      2 * (Qs.filter (fun Q => ¬ Function.Injective (color Q))).card +
      2 * (Qs.filter (fun Q => TwoPairs (color Q))).card +
      10 * (Qs.filter (fun Q => AllFour (color Q))).card ∧
    (Qs.filter (fun Q => 6 ≤ pairCount (color Q))).card =
      (Qs.filter (fun Q => AllFour (color Q))).card := by
  classical
  constructor
  · calc
      _ = ∑ Q ∈ Qs,
          (2 * (if ¬ Function.Injective (color Q) then 1 else 0) +
           2 * (if TwoPairs (color Q) then 1 else 0) +
           10 * (if AllFour (color Q) then 1 else 0)) := by
        apply sum_congr rfl
        intro Q hQ
        simpa only [hasCollision_iff_not_injective] using
          (four_color_classification (color Q) (closed Q hQ)).1
      _ = _ := by
        simp only [card_filter, mul_sum, sum_add_distrib]
  · congr 1
    exact filter_congr (fun Q hQ =>
      (four_color_classification (color Q) (closed Q hQ)).2.1)

end W08FourFaces
/- END frozen module FourFaceClassification -/

/- BEGIN frozen module GeometricFaceClosureNormalized; SHA256 5650dd28eedb0a679cca8329d214b3eed59ad9697b6ea06a6f82b7e94f218bf9 -/
/-
Actual geometric input for the finite four-face classification.
Normalization companion of the frozen GeometricFaceClosure.lean: all mathematical
statements and geometric proof steps are unchanged; unordered-set normalization
now includes pair_comm explicitly. The frozen file is preserved byte-for-byte.
Complete source, UNCOMPILED. FourFaceClassification.lean must be available
on the same Lean module search path.

The source of the closure theorem is the existing Erdos827Fan.complete_block.
This file converts its circle-radius conclusion through the actual
Erdos827RefinedGeo.radius_coloring interface.
-/
namespace W08GeometricFaces
open Finset EuclideanGeometry Erdos827
open scoped Classical

/-- The existing geometric closure expressed in the source's radius coloring. -/
theorem fourth_face_color {X : Finset ℝ²}
    (gp : InGeneralPosition (X : Set ℝ²))
    (col : Finset ℝ² → ℝ)
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r,
      col T = r ↔ OnCircleOfRadius T r)
    {a b c d : ℝ²} (m : ({a,b,c,d} : Finset ℝ²) ⊆ X)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    {r : ℝ} (abc : col {a,b,c} = r)
    (abd : col {a,b,d} = r) (acd : col {a,c,d} = r) :
    col {b,c,d} = r := by
  classical
  have ha : a ∈ X := m (by simp)
  have hb : b ∈ X := m (by simp)
  have hc : c ∈ X := m (by simp)
  have hd : d ∈ X := m (by simp)
  have sabc : ({a,b,c} : Finset ℝ²) ⊆ X :=
    insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))
  have sabd : ({a,b,d} : Finset ℝ²) ⊆ X :=
    insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hd))
  have sacd : ({a,c,d} : Finset ℝ²) ⊆ X :=
    insert_subset ha (insert_subset hc (singleton_subset_iff.mpr hd))
  have sbcd : ({b,c,d} : Finset ℝ²) ⊆ X :=
    insert_subset hb (insert_subset hc (singleton_subset_iff.mpr hd))
  have nABC : ({a,b,c} : Finset ℝ²).card = 3 := by simp [ab, ac, bc]
  have nABD : ({a,b,d} : Finset ℝ²).card = 3 := by simp [ab, ad, bd]
  have nACD : ({a,c,d} : Finset ℝ²).card = 3 := by simp [ac, ad, cd]
  have nBCD : ({b,c,d} : Finset ℝ²).card = 3 := by simp [bc, bd, cd]
  apply (track {b,c,d} sbcd nBCD r).mpr
  exact Erdos827Fan.complete_block gp m ab ac ad bc bd cd
    ((track {a,b,c} sabc nABC r).mp abc)
    ((track {a,b,d} sabd nABD r).mp abd)
    ((track {a,c,d} sacd nACD r).mp acd)

noncomputable def faceColors (col : Finset ℝ² → ℝ) (a b c d : ℝ²) : Fin 4 → ℝ :=
  ![col {a,b,c}, col {a,b,d}, col {a,c,d}, col {b,c,d}]

/-- All four implications excluding a three-plus-one radius pattern follow
from complete_block with the common vertex chosen appropriately. -/
theorem no_three_one {X : Finset ℝ²}
    (gp : InGeneralPosition (X : Set ℝ²))
    (col : Finset ℝ² → ℝ)
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r,
      col T = r ↔ OnCircleOfRadius T r)
    {a b c d : ℝ²} (m : ({a,b,c,d} : Finset ℝ²) ⊆ X)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    W08FourFaces.NoThreeOne (faceColors col a b c d) := by
  classical
  change
    (col {a,b,c} = col {a,b,d} → col {a,b,c} = col {a,c,d} →
      col {a,b,c} = col {b,c,d}) ∧
    (col {a,b,c} = col {a,b,d} → col {a,b,c} = col {b,c,d} →
      col {a,b,c} = col {a,c,d}) ∧
    (col {a,b,c} = col {a,c,d} → col {a,b,c} = col {b,c,d} →
      col {a,b,c} = col {a,b,d}) ∧
    (col {a,b,d} = col {a,c,d} → col {a,b,d} = col {b,c,d} →
      col {a,b,d} = col {a,b,c})
  have swap (i j k : ℝ²) : col {i,j,k} = col {j,i,k} := by
    apply congrArg col
    ext x
    simp only [mem_insert, mem_singleton]
    tauto
  have rotate (i j k : ℝ²) : col {i,j,k} = col {j,k,i} := by
    apply congrArg col
    ext x
    simp only [mem_insert, mem_singleton]
    tauto
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h01 h02
    exact (fourth_face_color gp col track m ab ac ad bc bd cd
      rfl h01.symm h02.symm).symm
  · intro h01 h03
    have mb : ({b,a,c,d} : Finset ℝ²) ⊆ X := by
      intro x hx
      apply m
      simp only [mem_insert, mem_singleton] at hx ⊢
      tauto
    exact (fourth_face_color gp col track mb ab.symm bc bd ac ad cd
      (r := col {a,b,c}) (swap b a c) ((swap b a d).trans h01.symm)
      h03.symm).symm
  · intro h02 h03
    have mc : ({c,a,b,d} : Finset ℝ²) ⊆ X := by
      intro x hx
      apply m
      simp only [mem_insert, mem_singleton] at hx ⊢
      tauto
    exact (fourth_face_color gp col track mc ac.symm bc.symm cd ab ad bd
      (r := col {a,b,c}) (rotate c a b) ((swap c a d).trans h02.symm)
      ((swap c b d).trans h03.symm)).symm
  · intro h12 h13
    have md : ({d,a,b,c} : Finset ℝ²) ⊆ X := by
      intro x hx
      apply m
      simp only [mem_insert, mem_singleton] at hx ⊢
      tauto
    exact (fourth_face_color gp col track md ad.symm bd.symm cd.symm ab ac bc
      (r := col {a,b,d}) (rotate d a b) ((rotate d a c).trans h12.symm)
      ((rotate d b c).trans h13.symm)).symm

/-- Complete local classification for four actual points, using the original
geometric general-position hypothesis and the original coloring interface. -/
theorem geometric_four_face_count {X : Finset ℝ²}
    (gp : InGeneralPosition (X : Set ℝ²))
    (col : Finset ℝ² → ℝ)
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r,
      col T = r ↔ OnCircleOfRadius T r)
    {a b c d : ℝ²} (m : ({a,b,c,d} : Finset ℝ²) ⊆ X)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    let f := faceColors col a b c d
    W08FourFaces.pairCount f =
      2 * (if W08FourFaces.HasCollision f then 1 else 0) +
      2 * (if W08FourFaces.TwoPairs f then 1 else 0) +
      10 * (if W08FourFaces.AllFour f then 1 else 0) ∧
    (6 ≤ W08FourFaces.pairCount f ↔ W08FourFaces.AllFour f) ∧
    (W08FourFaces.pairCount f = 4 ↔ W08FourFaces.TwoPairs f) ∧
    (0 < W08FourFaces.pairCount f ↔ W08FourFaces.HasCollision f) :=
  W08FourFaces.four_color_classification _ (no_three_one gp col track m ab ac ad bc bd cd)

end W08GeometricFaces
/- END frozen module GeometricFaceClosureNormalized -/

/- BEGIN frozen module GlobalCollisionIdentity; SHA256 b14d363b00290c12c075e5bf4c1303d6a120bf99212e7e1acbce333813e58e5c -/
/-
Global geometric collision identity from the actual source counts.

This file completes the previously missing unlabeled enumeration and
cardinality transport. Every mathematical assumption is geometric:
general position and the existing radius-coloring tracking property.
The desired arithmetic identity is not an input.

Complete source, UNCOMPILED: no Lean or official checker is available here.
The imported local workbench modules must be on the Lean module path.
The geometric normalization companion only makes unordered-set rewrites
explicit. The previously reviewed files are not modified.
-/
namespace W08GlobalCollision
open Finset EuclideanGeometry Erdos827
open scoped Classical

variable {α : Type*} [DecidableEq α]

/-- Choose the four vertices, using only the exact cardinality of Q. -/
noncomputable def vertexEquiv (Q : Finset α) (hQ : Q.card = 4) :
    Fin 4 ≃ {a : α // a ∈ Q} :=
  (Fintype.equivFinOfCardEq ((Fintype.card_coe Q).trans hQ)).symm

/-- A vertex of a four-set corresponds to the face omitting that vertex. -/
noncomputable def eraseEquivFaces (Q : Finset α) (hQ : Q.card = 4) :
    {a : α // a ∈ Q} ≃ {T : Finset α // T ∈ Q.powersetCard 3} :=
  Equiv.ofBijective
    (fun x : {a : α // a ∈ Q} =>
      (⟨Q.erase x.val, mem_powersetCard.mpr
        ⟨by intro y hy; exact (mem_erase.mp hy).2,
          by rw [card_erase_of_mem x.property, hQ]⟩⟩ :
        {T : Finset α // T ∈ Q.powersetCard 3}))
    (by
      constructor
      · intro x y h
        apply Subtype.ext
        by_contra hxy
        have hsets : Q.erase x.val = Q.erase y.val := congrArg Subtype.val h
        have hx : x.val ∈ Q.erase y.val :=
          mem_erase.mpr ⟨hxy, x.property⟩
        rw [← hsets] at hx
        exact (mem_erase.mp hx).1 rfl
      · intro T
        obtain ⟨hTQ, hT3⟩ := mem_powersetCard.mp T.property
        have hdiff : (Q \ T.val).card = 1 := by
          rw [card_sdiff_of_subset hTQ, hQ, hT3]
        obtain ⟨x, hx⟩ := card_eq_one.mp hdiff
        have hxmem : x ∈ Q \ T.val := by rw [hx]; simp
        obtain ⟨hxQ, hxT⟩ := mem_sdiff.mp hxmem
        have hsub : T.val ⊆ Q.erase x := by
          intro y hy
          exact mem_erase.mpr
            ⟨fun hyx => hxT (hyx ▸ hy), hTQ hy⟩
        have hEQ : T.val = Q.erase x :=
          eq_of_subset_of_card_le hsub
            (by rw [card_erase_of_mem hxQ, hQ, hT3])
        exact ⟨⟨x, hxQ⟩, Subtype.ext hEQ.symm⟩)

/-- The actual face enumeration, in omitted-vertex order. -/
noncomputable def faceEquiv (Q : Finset α) (hQ : Q.card = 4) :
    Fin 4 ≃ {T : Finset α // T ∈ Q.powersetCard 3} :=
  (vertexEquiv Q hQ).trans (eraseEquivFaces Q hQ)

theorem faceEquiv_val (Q : Finset α) (hQ : Q.card = 4) (i : Fin 4) :
    (faceEquiv Q hQ i).val = Q.erase (vertexEquiv Q hQ i).val := rfl

theorem vertex_enumeration (Q : Finset α) (hQ : Q.card = 4) :
    Q = {(vertexEquiv Q hQ 0).val, (vertexEquiv Q hQ 1).val,
      (vertexEquiv Q hQ 2).val, (vertexEquiv Q hQ 3).val} := by
  classical
  let e := vertexEquiv Q hQ
  let v : Fin 4 → α := fun i => (e i).val
  have himage : (univ : Finset (Fin 4)).image v = Q := by
    ext a
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact (e i).property
    · intro ha
      obtain ⟨i, hi⟩ := e.surjective ⟨a, ha⟩
      exact ⟨i, congrArg Subtype.val hi⟩
  have huniv : (univ : Finset (Fin 4)) = {0, 1, 2, 3} := by
    ext i
    fin_cases i <;> simp
  simpa only [huniv, image_insert, image_singleton, v, e] using himage.symm

/-- Total indexing function: the irrelevant non-four-set branch is zero. -/
noncomputable def fourColors (Q : Finset α) (col : Finset α → ℝ) :
    Fin 4 → ℝ :=
  if hQ : Q.card = 4 then fun i => col (faceEquiv Q hQ i).val
  else fun _ => 0

/-- Transport the actual filtered ordered-pair relation along a finite bijection. -/
theorem equalPairs_card_transport {γ : Type*} [DecidableEq γ]
    (F : Finset γ) (col : γ → ℝ) (e : Fin 4 ≃ {x : γ // x ∈ F}) :
    W08FourFaces.pairCount (fun i => col (e i).val) =
      ((F ×ˢ F).filter (fun xy => xy.1 ≠ xy.2 ∧ col xy.1 = col xy.2)).card := by
  classical
  unfold W08FourFaces.pairCount
  refine card_bij (fun ij _ => ((e ij.1).val, (e ij.2).val)) ?_ ?_ ?_
  · intro ij hij
    obtain ⟨_, hne, hcol⟩ := mem_filter.mp hij
    refine mem_filter.mpr
      ⟨mem_product.mpr ⟨(e ij.1).property, (e ij.2).property⟩, ?_, hcol⟩
    intro h
    exact hne (e.injective (Subtype.ext h))
  · intro ij hij kl hkl h
    apply Prod.ext
    · apply e.injective
      exact Subtype.ext (congrArg Prod.fst h)
    · apply e.injective
      exact Subtype.ext (congrArg Prod.snd h)
  · intro xy hxy
    obtain ⟨hprod, hne, hcol⟩ := mem_filter.mp hxy
    obtain ⟨hx, hy⟩ := mem_product.mp hprod
    let i : Fin 4 := e.symm ⟨xy.1, hx⟩
    let j : Fin 4 := e.symm ⟨xy.2, hy⟩
    have hi : (e i).val = xy.1 := by simp [i]
    have hj : (e j).val = xy.2 := by simp [j]
    refine ⟨(i,j), ?_, Prod.ext hi hj⟩
    apply mem_filter.mpr
    refine ⟨by simp, ?_, ?_⟩
    · intro he
      apply hne
      have hv := congrArg (fun k => (e k).val) he
      simpa only [hi, hj] using hv
    · simpa only [hi, hj] using hcol

/-- Injectivity of indexed colors is exactly injectivity on the actual face set. -/
theorem injective_colors_transport {γ : Type*} [DecidableEq γ]
    (F : Finset γ) (col : γ → ℝ) (e : Fin 4 ≃ {x : γ // x ∈ F}) :
    Function.Injective (fun i => col (e i).val) ↔
      Set.InjOn col (F : Set γ) := by
  constructor
  · intro hinj a ha b hb hab
    have hij : e.symm ⟨a, ha⟩ = e.symm ⟨b, hb⟩ :=
      hinj (by simpa using hab)
    have hv := congrArg (fun i => (e i).val) hij
    simpa using hv
  · intro hinj i j hij
    apply e.injective
    apply Subtype.ext
    exact hinj (e i).property (e j).property hij

/-- All four indexed colors agree exactly when all actual face colors agree. -/
theorem allFour_colors_transport {γ : Type*} [DecidableEq γ]
    (F : Finset γ) (col : γ → ℝ) (e : Fin 4 ≃ {x : γ // x ∈ F}) :
    W08FourFaces.AllFour (fun i => col (e i).val) ↔
      ∀ a ∈ F, ∀ b ∈ F, col a = col b := by
  rw [W08FourFaces.allFour_iff_constant]
  constructor
  · intro h a ha b hb
    have ha0 := h (e.symm ⟨a, ha⟩)
    have hb0 := h (e.symm ⟨b, hb⟩)
    simpa using ha0.trans hb0.symm
  · intro h i
    exact h (e i).val (e i).property (e 0).val (e 0).property

theorem fourColors_injective_iff (Q : Finset α) (col : Finset α → ℝ)
    (hQ : Q.card = 4) :
    Function.Injective (fourColors Q col) ↔
      Set.InjOn col (Q.powersetCard 3 : Set (Finset α)) := by
  rw [fourColors, dif_pos hQ]
  exact injective_colors_transport (Q.powersetCard 3) col (faceEquiv Q hQ)

theorem fourColors_allFour_iff (Q : Finset α) (col : Finset α → ℝ)
    (hQ : Q.card = 4) :
    W08FourFaces.AllFour (fourColors Q col) ↔
      ∀ T ∈ Q.powersetCard 3, ∀ U ∈ Q.powersetCard 3, col T = col U := by
  rw [fourColors, dif_pos hQ]
  exact allFour_colors_transport (Q.powersetCard 3) col (faceEquiv Q hQ)

theorem pairCount_eq_source_fiber (X Q : Finset α) (col : Finset α → ℝ)
    (hQ : Q ∈ X.powersetCard 4) :
    W08FourFaces.pairCount (fourColors Q col) =
      (W08CollisionFibers.collisionFiber X col Q).card := by
  obtain ⟨hQX, hQ4⟩ := mem_powersetCard.mp hQ
  rw [fourColors, dif_pos hQ4,
    W08CollisionFibers.fiber_eq_facePairs X Q col hQX hQ4]
  simpa only [W08CollisionFibers.facePairs] using
    equalPairs_card_transport (Q.powersetCard 3) col (faceEquiv Q hQ4)

private theorem fourColors_eq_omissions (Q : Finset α) (col : Finset α → ℝ)
    (hQ : Q.card = 4) : fourColors Q col =
      fun i => col (Q.erase (vertexEquiv Q hQ i).val) := by
  funext i
  rw [fourColors, dif_pos hQ, faceEquiv_val]

private theorem erase_of_four_members (Q : Finset α)
    (u b c d : α) (ub : u ≠ b) (uc : u ≠ c) (ud : u ≠ d)
    (order : ∀ x, x ∈ Q ↔ x = u ∨ x = b ∨ x = c ∨ x = d) :
    Q.erase u = {b,c,d} := by
  ext x
  simp only [mem_erase, order, mem_insert, mem_singleton]
  constructor
  · rintro ⟨n, hu | rest⟩
    · exact False.elim (n hu)
    · exact rest
  · intro rest
    refine ⟨?_, Or.inr rest⟩
    rintro rfl
    exact rest.elim ub (fun h => h.elim uc ud)

/- The omitted-vertex table is a finite-set identity for arbitrary points. -/
set_option maxHeartbeats 4000000 in
private theorem omissions_colors (Q : Finset α) (v : Fin 4 → α)
    (vinj : Function.Injective v) (henum : Q = {v 0, v 1, v 2, v 3})
    (col : Finset α → ℝ) :
    (fun i => col (Q.erase (v i))) =
      ![col {v 3,v 2,v 1}, col {v 3,v 2,v 0},
        col {v 3,v 1,v 0}, col {v 2,v 1,v 0}] := by
  have n01 : v 0 ≠ v 1 := fun h => (by decide : (0 : Fin 4) ≠ 1) (vinj h)
  have n02 : v 0 ≠ v 2 := fun h => (by decide : (0 : Fin 4) ≠ 2) (vinj h)
  have n03 : v 0 ≠ v 3 := fun h => (by decide : (0 : Fin 4) ≠ 3) (vinj h)
  have n12 : v 1 ≠ v 2 := fun h => (by decide : (1 : Fin 4) ≠ 2) (vinj h)
  have n13 : v 1 ≠ v 3 := fun h => (by decide : (1 : Fin 4) ≠ 3) (vinj h)
  have n23 : v 2 ≠ v 3 := fun h => (by decide : (2 : Fin 4) ≠ 3) (vinj h)
  have hpoint (x : α) : x ∈ Q ↔
      x = v 0 ∨ x = v 1 ∨ x = v 2 ∨ x = v 3 := by
    rw [henum]
    simp only [mem_insert, mem_singleton]
  have e0 := erase_of_four_members Q (v 0) (v 3) (v 2) (v 1) n03 n02 n01
    (fun x => by rw [hpoint]; tauto)
  have e1 := erase_of_four_members Q (v 1) (v 3) (v 2) (v 0) n13 n12 n01.symm
    (fun x => by rw [hpoint]; tauto)
  have e2 := erase_of_four_members Q (v 2) (v 3) (v 1) (v 0) n23 n12.symm n02.symm
    (fun x => by rw [hpoint]; tauto)
  have e3 := erase_of_four_members Q (v 3) (v 2) (v 1) (v 0) n23.symm n13.symm n03.symm
    (fun x => by rw [hpoint]; tauto)
  funext i
  fin_cases i
  · exact congrArg col e0
  · exact congrArg col e1
  · exact congrArg col e2
  · exact congrArg col e3

private theorem transfer_noThreeOne (f g : Fin 4 → ℝ) (hfg : f = g)
    (hg : W08FourFaces.NoThreeOne g) : W08FourFaces.NoThreeOne f := by
  subst f
  exact hg

set_option maxHeartbeats 4000000 in
private theorem noThreeOne_omissions (X Q : Finset ℝ²)
    (gp : InGeneralPosition (X : Set ℝ²)) (col : Finset ℝ² → ℝ)
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r,
      col T = r ↔ OnCircleOfRadius T r)
    (hQX : Q ⊆ X) (v : Fin 4 → ℝ²) (vinj : Function.Injective v)
    (henum : Q = {v 0, v 1, v 2, v 3}) :
    W08FourFaces.NoThreeOne (fun i => col (Q.erase (v i))) := by
  classical
  have hmem : ({v 3,v 2,v 1,v 0} : Finset ℝ²) ⊆ X := by
    intro x hx
    apply hQX
    rw [henum]
    simp only [mem_insert, mem_singleton] at hx ⊢
    tauto
  apply transfer_noThreeOne _ (W08GeometricFaces.faceColors col (v 3) (v 2) (v 1) (v 0))
  · exact omissions_colors Q v vinj henum col
  · have ne (i j : Fin 4) (hij : i ≠ j) : v i ≠ v j := fun e => hij (vinj e)
    exact W08GeometricFaces.no_three_one (a := v 3) (b := v 2) (c := v 1) (d := v 0)
      gp col track hmem (ne 3 2 (by decide)) (ne 3 1 (by decide)) (ne 3 0 (by decide))
        (ne 2 1 (by decide)) (ne 2 0 (by decide)) (ne 1 0 (by decide))

theorem fourColors_noThreeOne (X : Finset ℝ²)
    (gp : InGeneralPosition (X : Set ℝ²))
    (col : Finset ℝ² → ℝ)
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r,
      col T = r ↔ OnCircleOfRadius T r)
    (Q : Finset ℝ²) (hQ : Q ∈ X.powersetCard 4) :
    W08FourFaces.NoThreeOne (fourColors Q col) := by
  classical
  obtain ⟨hQX, hQ4⟩ := mem_powersetCard.mp hQ
  have vinj : Function.Injective (fun i : Fin 4 => (vertexEquiv Q hQ4 i).val) :=
    Subtype.val_injective.comp (vertexEquiv Q hQ4).injective
  exact Eq.mpr (congrArg (fun f : Fin 4 → ℝ => W08FourFaces.NoThreeOne f)
    (fourColors_eq_omissions Q col hQ4))
    (noThreeOne_omissions X Q gp col track hQX _ vinj (vertex_enumeration Q hQ4))

/-- The exact global geometric collision identity and the source d3=d4 set equality.

No size-37 or no-rainbow assumption is needed here. The only premises are
the original general-position hypothesis and the radius-color tracking
property supplied by Erdos827RefinedGeo.radius_coloring.
-/
theorem geometric_collision_identity (X : Finset ℝ²)
    (gp : InGeneralPosition (X : Set ℝ²))
    (col : Finset ℝ² → ℝ)
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r,
      col T = r ↔ OnCircleOfRadius T r) :
    (W08CollisionFibers.collisionPairs X col).card =
      2 * (W08CollisionFibers.badFourSets X col).card +
      2 * (W08CollisionFibers.twoPairFourSets X col).card +
      10 * (W08CollisionFibers.monoFourSets X col).card ∧
    W08CollisionFibers.denseFourSets X col =
      W08CollisionFibers.monoFourSets X col := by
  classical
  let Qs := X.powersetCard 4
  have closed : ∀ Q ∈ Qs, W08FourFaces.NoThreeOne (fourColors Q col) :=
    fun Q hQ => fourColors_noThreeOne X gp col track Q hQ
  have indexed :=
    W08FourFaces.indexed_collision_identity Qs (fun Q => fourColors Q col) closed
  have hbad : (Qs.filter (fun Q => ¬ Function.Injective (fourColors Q col))) =
      W08CollisionFibers.badFourSets X col := by
    change (X.powersetCard 4).filter
      (fun Q => ¬ Function.Injective (fourColors Q col)) =
      (X.powersetCard 4).filter
        (fun Q => ¬ Set.InjOn col (Q.powersetCard 3 : Set (Finset ℝ²)))
    apply filter_congr
    intro Q hQ
    exact not_congr (fourColors_injective_iff Q col (mem_powersetCard.mp hQ).2)
  have hmono : (Qs.filter (fun Q => W08FourFaces.AllFour (fourColors Q col))) =
      W08CollisionFibers.monoFourSets X col := by
    change (X.powersetCard 4).filter
      (fun Q => W08FourFaces.AllFour (fourColors Q col)) =
      (X.powersetCard 4).filter
        (fun Q => ∀ T ∈ Q.powersetCard 3, ∀ U ∈ Q.powersetCard 3, col T = col U)
    apply filter_congr
    intro Q hQ
    exact fourColors_allFour_iff Q col (mem_powersetCard.mp hQ).2
  have htwo : (Qs.filter (fun Q => W08FourFaces.TwoPairs (fourColors Q col))) =
      W08CollisionFibers.twoPairFourSets X col := by
    change (X.powersetCard 4).filter
      (fun Q => W08FourFaces.TwoPairs (fourColors Q col)) =
      (X.powersetCard 4).filter
        (fun Q => (W08CollisionFibers.collisionFiber X col Q).card = 4)
    apply filter_congr
    intro Q hQ
    have hfour :=
      (W08FourFaces.four_color_classification (fourColors Q col) (closed Q hQ)).2.2.1
    rw [pairCount_eq_source_fiber X Q col hQ] at hfour
    exact hfour.symm
  constructor
  · calc
      _ = ∑ Q ∈ Qs, (W08CollisionFibers.collisionFiber X col Q).card :=
        W08CollisionFibers.total_eq_sum_fibers X col
      _ = ∑ Q ∈ Qs, W08FourFaces.pairCount (fourColors Q col) := by
        apply sum_congr rfl
        intro Q hQ
        exact (pairCount_eq_source_fiber X Q col hQ).symm
      _ = _ := by
        simpa only [hbad, htwo, hmono] using indexed.1
  · change (X.powersetCard 4).filter
      (fun Q => 6 ≤ (W08CollisionFibers.collisionFiber X col Q).card) =
      (X.powersetCard 4).filter
        (fun Q => ∀ T ∈ Q.powersetCard 3, ∀ U ∈ Q.powersetCard 3, col T = col U)
    apply filter_congr
    intro Q hQ
    have hsix :=
      (W08FourFaces.four_color_classification (fourColors Q col) (closed Q hQ)).2.1
    rw [pairCount_eq_source_fiber X Q col hQ] at hsix
    exact hsix.trans (fourColors_allFour_iff Q col (mem_powersetCard.mp hQ).2)

/-- Instantiate the existing geometric radius coloring: the collision counts
satisfy the global identity for some coloring with the exact tracking property. -/
theorem exists_geometric_collision_identity (X : Finset ℝ²)
    (gp : InGeneralPosition (X : Set ℝ²)) :
    ∃ col : Finset ℝ² → ℝ,
      (∀ T ⊆ X, T.card = 3 → ∀ r, col T = r ↔ OnCircleOfRadius T r) ∧
      (W08CollisionFibers.collisionPairs X col).card =
        2 * (W08CollisionFibers.badFourSets X col).card +
        2 * (W08CollisionFibers.twoPairFourSets X col).card +
        10 * (W08CollisionFibers.monoFourSets X col).card ∧
      W08CollisionFibers.denseFourSets X col =
        W08CollisionFibers.monoFourSets X col := by
  obtain ⟨col, track, _⟩ := Erdos827RefinedGeo.radius_coloring X gp
  exact ⟨col, track, geometric_collision_identity X gp col track⟩

end W08GlobalCollision
/- END frozen module GlobalCollisionIdentity -/

/- BEGIN frozen module FourCycleTransport; SHA256 2b198120aabf512208ae2dfa6304100e703c264b84645eac57d9fb3950cd9f4a -/
/-
# Transport the actual four-cycle geometry to the finite counting predicates

Complete intended local source, UNCOMPILED. The imported local global-collision
and complementary-pair sources are also uncompiled. No kernel or checker result
is claimed. This file uses the normalized geometric dependency chain only.

The geometric main theorem derives membership in the actual `twoPairFourSets`.
It does not assume that the ring is a two-pair set, nor a bound on its collision
fiber. The final weight helpers use the literal sum of the two endpoint vectors.
-/

namespace W08FourCycleGeometry
open Finset EuclideanGeometry Erdos827
open W08CollisionFibers W08GlobalCollision W08ComplementaryPairs
open scoped Classical

/-- Two different color classes, each containing two specified distinct items,
give four ordered equal-color pairs in the actual filtered product. -/
lemma four_ordered_equal_pairs {α : Type*} [DecidableEq α]
    (F : Finset α) (col : α → ℝ) {u0 u1 v0 v1 : α}
    (hu0 : u0 ∈ F) (hu1 : u1 ∈ F) (hv0 : v0 ∈ F) (hv1 : v1 ∈ F)
    (hu : u0 ≠ u1) (hv : v0 ≠ v1)
    (cu : col u0 = col u1) (cv : col v0 = col v1)
    (different : col u0 ≠ col v0) :
    4 ≤ ((F ×ˢ F).filter (fun uv => uv.1 ≠ uv.2 ∧ col uv.1 = col uv.2)).card := by
  have n00 : u0 ≠ v0 := fun h => different (congrArg col h)
  have n01 : u0 ≠ v1 := by
    intro h
    exact different ((congrArg col h).trans cv.symm)
  have n10 : u1 ≠ v0 := by
    intro h
    exact different (cu.trans (congrArg col h))
  have n11 : u1 ≠ v1 := by
    intro h
    exact different (cu.trans ((congrArg col h).trans cv.symm))
  have p01 : (u0,u1) ≠ (u1,u0) := fun h => hu (congrArg Prod.fst h)
  have p02 : (u0,u1) ≠ (v0,v1) := fun h => n00 (congrArg Prod.fst h)
  have p03 : (u0,u1) ≠ (v1,v0) := fun h => n01 (congrArg Prod.fst h)
  have p12 : (u1,u0) ≠ (v0,v1) := fun h => n10 (congrArg Prod.fst h)
  have p13 : (u1,u0) ≠ (v1,v0) := fun h => n11 (congrArg Prod.fst h)
  have p23 : (v0,v1) ≠ (v1,v0) := fun h => hv (congrArg Prod.fst h)
  let P : Finset (α × α) := {(u0,u1),(u1,u0),(v0,v1),(v1,v0)}
  have hP : P.card = 4 := by
    simp [P, p01, p02, p03, p12, p13, p23]
  have hsub : P ⊆ (F ×ˢ F).filter
      (fun uv => uv.1 ≠ uv.2 ∧ col uv.1 = col uv.2) := by
    intro uv huv
    simp only [P, mem_insert, mem_singleton] at huv
    rcases huv with rfl | rfl | rfl | rfl
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨hu0, hu1⟩, hu, cu⟩
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨hu1, hu0⟩, hu.symm, cu.symm⟩
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨hv0, hv1⟩, hv, cv⟩
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨hv1, hv0⟩, hv.symm, cv.symm⟩
  have h := card_le_card hsub
  rw [hP] at h
  exact h

/-- A general-position parallelogram belongs to the actual source's two-pair
four-set family. The proof derives its fiber cardinality four from actual
radius pairs and the previously proved global four-face classification. -/
theorem parallelogram_mem_twoPairFourSets {X : Finset ℝ²}
    (gp : InGeneralPosition (X : Set ℝ²))
    (col : Finset ℝ² → ℝ)
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r,
      col T = r ↔ OnCircleOfRadius T r)
    {a b c d : ℝ²} (m : ({a,b,c,d} : Finset ℝ²) ⊆ X)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (para : a + d = b + c) :
    ({a,b,c,d} : Finset ℝ²) ∈ twoPairFourSets X col := by
  let Q : Finset ℝ² := {a,b,c,d}
  have hQ4 : Q.card = 4 := by simp [Q, ab, ac, ad, bc, bd, cd]
  have hQX : Q ⊆ X := m
  have hQ : Q ∈ X.powersetCard 4 := mem_powersetCard.mpr ⟨hQX, hQ4⟩
  have f0 : ({a,b,c} : Finset ℝ²) ∈ Q.powersetCard 3 := by
    apply mem_powersetCard.mpr
    constructor
    · intro x hx
      simp only [Q, mem_insert, mem_singleton] at hx ⊢
      tauto
    · simp [ab, ac, bc]
  have f1 : ({a,b,d} : Finset ℝ²) ∈ Q.powersetCard 3 := by
    apply mem_powersetCard.mpr
    constructor
    · intro x hx
      simp only [Q, mem_insert, mem_singleton] at hx ⊢
      tauto
    · simp [ab, ad, bd]
  have f2 : ({a,c,d} : Finset ℝ²) ∈ Q.powersetCard 3 := by
    apply mem_powersetCard.mpr
    constructor
    · intro x hx
      simp only [Q, mem_insert, mem_singleton] at hx ⊢
      tauto
    · simp [ac, ad, cd]
  have f3 : ({b,c,d} : Finset ℝ²) ∈ Q.powersetCard 3 := by
    apply mem_powersetCard.mpr
    constructor
    · intro x hx
      simp only [Q, mem_insert, mem_singleton] at hx ⊢
      tauto
    · simp [bc, bd, cd]
  have circle_to_color : ∀ T ∈ Q.powersetCard 3, ∀ r,
      OnCircleOfRadius T r → col T = r := by
    intro T hT r hr
    obtain ⟨tQ, t3⟩ := mem_powersetCard.mp hT
    exact (track T (tQ.trans hQX) t3 r).mpr hr
  obtain ⟨r, s, different, hABC, hBCD, hABD, hACD⟩ :=
    parallelogram_radius_pairs gp m ab ac ad bc bd cd para
  have c0 := circle_to_color _ f0 r hABC
  have c3 := circle_to_color _ f3 r hBCD
  have c1 := circle_to_color _ f1 s hABD
  have c2 := circle_to_color _ f2 s hACD
  have c01 : col {a,b,c} ≠ col {a,b,d} := by
    intro h
    exact different (c0.symm.trans (h.trans c1))
  have n03 : ({a,b,c} : Finset ℝ²) ≠ {b,c,d} := by
    intro h
    have ha : a ∈ ({b,c,d} : Finset ℝ²) := by rw [← h]; simp
    simp [ab, ac, ad] at ha
  have n12 : ({a,b,d} : Finset ℝ²) ≠ {a,c,d} := by
    intro h
    have hb : b ∈ ({a,c,d} : Finset ℝ²) := by rw [← h]; simp
    simp [ab.symm, bc, bd] at hb
  have lower : 4 ≤ (collisionFiber X col Q).card := by
    rw [fiber_eq_facePairs X Q col hQX hQ4]
    exact four_ordered_equal_pairs (Q.powersetCard 3) col f0 f3 f1 f2
      n03 n12 (c0.trans c3.symm) (c1.trans c2.symm) c01
  have noall : ¬ W08FourFaces.AllFour (fourColors Q col) := by
    intro h
    have same := (fourColors_allFour_iff Q col hQ4).mp h
    exact c01 (same _ f0 _ f1)
  have classified := W08FourFaces.four_color_classification (fourColors Q col)
    (fourColors_noThreeOne X gp col track Q hQ)
  have upper : W08FourFaces.pairCount (fourColors Q col) ≤ 4 := by
    have identity := classified.1
    rw [if_neg noall] at identity
    have hcollision : (if W08FourFaces.HasCollision (fourColors Q col)
        then 1 else 0 : ℕ) ≤ 1 := by split <;> decide
    have htwo : (if W08FourFaces.TwoPairs (fourColors Q col)
        then 1 else 0 : ℕ) ≤ 1 := by split <;> decide
    omega
  rw [pairCount_eq_source_fiber X Q col hQ] at upper
  have hc : (collisionFiber X col Q).card = 4 := Nat.le_antisymm upper lower
  simpa only [twoPairFourSets, mem_filter] using And.intro hQ hc

/-- The actual ring of an equal-radius fan four-cycle is in the source's d22
family. No color partition or collision cardinality is an input. -/
theorem four_cycle_ring_mem_twoPairFourSets {X : Finset ℝ²}
    (gp : InGeneralPosition (X : Set ℝ²))
    (col : Finset ℝ² → ℝ)
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r,
      col T = r ↔ OnCircleOfRadius T r)
    {a b c d e : ℝ²} (m : ({a,b,c,d,e} : Finset ℝ²) ⊆ X)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e)
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e)
    (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e)
    {r : ℝ} (abc : OnCircleOfRadius {a,b,c} r)
    (acd : OnCircleOfRadius {a,c,d} r)
    (ade : OnCircleOfRadius {a,d,e} r)
    (aeb : OnCircleOfRadius {a,e,b} r) :
    ({b,c,d,e} : Finset ℝ²) ∈ twoPairFourSets X col := by
  have para := four_cycle_parallelogram gp m ab ac ad ae bc bd be cd ce de
    abc acd ade aeb
  have ring : ({b,c,e,d} : Finset ℝ²) ⊆ X := by
    intro x hx
    apply m
    simp only [mem_insert, mem_singleton] at hx ⊢
    tauto
  have h := parallelogram_mem_twoPairFourSets gp col track ring
    bc be bd ce cd de.symm para
  have reorder : ({b,c,e,d} : Finset ℝ²) = {b,c,d,e} := by
    ext x
    simp only [mem_insert, mem_singleton]
    tauto
  simpa only [reorder] using h

/-- The literal geometric weight used by the complementary-pair count. -/
noncomputable def pointSum (B : Finset ℝ²) : ℝ² := ∑ x ∈ B, x

lemma pointSum_pair {b c : ℝ²} (bc : b ≠ c) :
    pointSum {b,c} = b + c := by
  simp [pointSum, bc]

/-- Actual four distinct points give the two complementary boundary sides. -/
lemma boundary_pair_partition {b c d e : ℝ²}
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e)
    (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e) :
    ({b,c} : Finset ℝ²) ∈ ({b,c,d,e} : Finset ℝ²).powersetCard 2 ∧
    ({d,e} : Finset ℝ²) ∈ ({b,c,d,e} : Finset ℝ²).powersetCard 2 ∧
    ({b,c} : Finset ℝ²) ∩ {d,e} = ∅ ∧
    ({b,c} : Finset ℝ²) ∪ {d,e} = {b,c,d,e} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply mem_powersetCard.mpr
    constructor
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx ⊢
      tauto
    · exact card_pair bc
  · apply mem_powersetCard.mpr
    constructor
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx ⊢
      tauto
    · exact card_pair de
  · ext x
    constructor
    · intro hx
      obtain ⟨hB, hC⟩ := mem_inter.mp hx
      simp only [mem_insert, mem_singleton] at hB hC
      have bad : False := by
        rcases hB with rfl | rfl
        · rcases hC with h | h
          · exact bd h
          · exact be h
        · rcases hC with h | h
          · exact cd h
          · exact ce h
      exact bad.elim
    · intro hx
      simp at hx
  · ext x
    simp only [mem_union, mem_insert, mem_singleton]
    tauto

/-- The diagonal pair supplies the actual equal-complement witness required
by `orderedUnequalPairs_card_le_four`. -/
theorem parallelogram_equal_complement {b c d e : ℝ²}
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e)
    (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e)
    (para : b + d = c + e) :
    ∃ B ∈ ({b,c,d,e} : Finset ℝ²).powersetCard 2,
      pointSum B = pointSum (({b,c,d,e} : Finset ℝ²) \ B) := by
  have data := boundary_pair_partition bd bc be cd.symm de ce
  have reorder : ({b,d,c,e} : Finset ℝ²) = {b,c,d,e} := by
    ext x
    simp only [mem_insert, mem_singleton]
    tauto
  have diag : ({b,d} : Finset ℝ²) ∈ ({b,c,d,e} : Finset ℝ²).powersetCard 2 := by
    simpa only [reorder] using data.1
  have hun : ({b,d} : Finset ℝ²) ∪ {c,e} = {b,c,d,e} := by
    simpa only [reorder] using data.2.2.2
  have complement : ({c,e} : Finset ℝ²) = ({b,c,d,e} : Finset ℝ²) \ {b,d} :=
    complement_of_partition data.2.2.1 hun
  refine ⟨{b,d}, diag, ?_⟩
  rw [← complement, pointSum_pair bd, pointSum_pair ce]
  exact para

/-- The original ordered boundary sides are actual members of the finite
unequal-weight relation; the parallelogram relation excludes the diagonals. -/
theorem parallelogram_boundary_mem_orderedUnequalPairs {b c d e : ℝ²}
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e)
    (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e)
    (para : b + d = c + e) :
    (({b,c} : Finset ℝ²), ({d,e} : Finset ℝ²)) ∈
      orderedUnequalPairs {b,c,d,e} pointSum := by
  have data := boundary_pair_partition bc bd be cd ce de
  simp only [orderedUnequalPairs, mem_filter, mem_product]
  refine ⟨⟨data.1, data.2.1⟩, data.2.2.1, data.2.2.2, ?_⟩
  rw [pointSum_pair bc, pointSum_pair de]
  exact parallelogram_boundary_sums_ne para cd

/-- Literal deletion/union identities for the two opposite labeled fan faces. -/
lemma labelled_opposite_erasure {a b c d e : ℝ²}
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e) :
    ({a,b,c} : Finset ℝ²).erase a = {b,c} ∧
    ({a,d,e} : Finset ℝ²).erase a = {d,e} ∧
    (({a,b,c} : Finset ℝ²) ∪ {a,d,e}).erase a = {b,c,d,e} := by
  refine ⟨?_, ?_, ?_⟩
  · rw [erase_insert (show a ∉ ({b,c} : Finset ℝ²) by simp [ab, ac])]
  · rw [erase_insert (show a ∉ ({d,e} : Finset ℝ²) by simp [ad, ae])]
  · have hun : ({a,b,c} : Finset ℝ²) ∪ {a,d,e} = insert a {b,c,d,e} := by
      ext x
      simp only [mem_union, mem_insert, mem_singleton]
      tauto
    rw [hun, erase_insert (show a ∉ ({b,c,d,e} : Finset ℝ²) by
      simp [ab, ac, ad, ae])]

/-- The pointwise data consumed by the actual ordered bad-pair fiber count.
The caller supplies only the original geometric inputs for a fan four-cycle. -/
theorem four_cycle_counting_data {X : Finset ℝ²}
    (gp : InGeneralPosition (X : Set ℝ²))
    (col : Finset ℝ² → ℝ)
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r,
      col T = r ↔ OnCircleOfRadius T r)
    {a b c d e : ℝ²} (m : ({a,b,c,d,e} : Finset ℝ²) ⊆ X)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e)
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e)
    (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e)
    {r : ℝ} (abc : OnCircleOfRadius {a,b,c} r)
    (acd : OnCircleOfRadius {a,c,d} r)
    (ade : OnCircleOfRadius {a,d,e} r)
    (aeb : OnCircleOfRadius {a,e,b} r) :
    ({b,c,d,e} : Finset ℝ²) ∈ twoPairFourSets X col ∧
    (({b,c} : Finset ℝ²), ({d,e} : Finset ℝ²)) ∈
      orderedUnequalPairs {b,c,d,e} pointSum ∧
    ∃ B ∈ ({b,c,d,e} : Finset ℝ²).powersetCard 2,
      pointSum B = pointSum (({b,c,d,e} : Finset ℝ²) \ B) := by
  have para := four_cycle_parallelogram gp m ab ac ad ae bc bd be cd ce de
    abc acd ade aeb
  exact ⟨four_cycle_ring_mem_twoPairFourSets gp col track m
      ab ac ad ae bc bd be cd ce de abc acd ade aeb,
    parallelogram_boundary_mem_orderedUnequalPairs bc bd be cd ce de para,
    parallelogram_equal_complement bc bd be cd ce de para⟩

end W08FourCycleGeometry
/- END frozen module FourCycleTransport -/

/- BEGIN frozen module GeometricBadPairs; SHA256 8248a5665aa3f62ab541c12de5519d1dc4d93d22f9bf270db44b78cf08b90cb8 -/
/-
# Bound the actual double-common-neighbor correction by 132 d22

Complete local proof-source candidate, UNCOMPILED. No cardinal correction
bound is assumed. An actual pair in the source graph first gives an induced
four-cycle. Its four triangles are then labeled by four distinct ring points.
The fixed-radius geometry proves that the ring is an actual two-pair four-set,
that the two boundary sides have unequal sums, and that its diagonal sides
have equal sums. The finite complementary-pair injection supplies the factor
four, and the remaining 33 possible apices supply the factor 132.
-/

namespace W08GeometricBadPairs
open Finset EuclideanGeometry Erdos827
open W08ExcessCounting W08CollisionFibers W08SourceGraphSlack
open W08GraphSlack W08NoRainbowGraph W08FourCycleLabels
open W08FourCycleFiberCount W08FourCycleGeometry W08ComplementaryPairs
open scoped Classical

variable {α : Type*} [DecidableEq α]

private lemma card_filter_product {γ δ : Type*} (S : Finset γ) (T : Finset δ)
    (P : γ → δ → Prop) [∀ u v, Decidable (P u v)] :
    ((S ×ˢ T).filter (fun z => P z.1 z.2)).card =
      ∑ u ∈ S, (T.filter (P u)).card := by
  rw [card_filter, sum_product]
  simp only [card_filter]

/-- The actual global family counted by the graph correction. -/
noncomputable def doubleFlags (X : Finset α) (c : Finset α → ℝ) :
    Finset (Flag α) :=
  (X ×ˢ (X.powersetCard 3 ×ˢ X.powersetCard 3)).filter
    (fun f => f.2 ∈ doubleCommonPairs (vertexTriangles X f.1) (Adj c f.1))

/-- Count the same flags first by apex. -/
theorem doubleFlags_card (X : Finset α) (c : Finset α → ℝ) :
    (doubleFlags X c).card = doublePairTotal X c := by
  unfold doubleFlags doublePairTotal
  have row (a : α) :
      ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
        (fun p => p ∈ doubleCommonPairs (vertexTriangles X a) (Adj c a))) =
        doubleCommonPairs (vertexTriangles X a) (Adj c a) := by
    ext p
    simp only [mem_filter]
    constructor
    · exact And.right
    · intro h
      have hbase := (mem_filter.mp (mem_filter.mp h).1).1
      obtain ⟨hleft, hright⟩ := mem_product.mp hbase
      exact ⟨mem_product.mpr ⟨(mem_filter.mp hleft).1, (mem_filter.mp hright).1⟩, h⟩
  calc
    _ = ∑ a ∈ X, ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
        (fun p => p ∈ doubleCommonPairs (vertexTriangles X a) (Adj c a))).card := by
      simp only [card_filter, sum_product]
    _ = _ := by
      apply sum_congr rfl
      intro a _
      rw [row]

/-- An actual graph flag satisfies every pointwise field of the finite
counting injection. Both nonadjacent-intersection exclusions are derived
using the common colors, rather than inferred from nonadjacency alone. -/
theorem doubleFlag_admissible (X : Finset ℝ²) (c : Finset ℝ² → ℝ)
    (gp : InGeneralPosition (X : Set ℝ²))
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r,
      c T = r ↔ OnCircleOfRadius T r)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r,
      ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2)
    {f : Flag ℝ²} (hf : f ∈ doubleFlags X c) :
    Admissible X (twoPairFourSets X c) pointSum f := by
  rcases f with ⟨a, T0, T2⟩
  simp only [doubleFlags, mem_filter] at hf
  obtain ⟨hbase, hpair⟩ := hf
  have ha : a ∈ X := (mem_product.mp hbase).1
  obtain ⟨T1, h1, T3, h3, h0, h2,
      n02, _n01, _n03, _n21, _n23, n13,
      e01, e12, e23, e30, not02, not13⟩ :=
    doubleCommonPairs_cycle (vertexTriangles X a) (Adj c a)
      (adj_symmetric c a) (adj_irreflexive c a)
      (degree_cap X c edges a) hpair
  obtain ⟨h03, a0⟩ := mem_filter.mp h0
  obtain ⟨h13, a1⟩ := mem_filter.mp h1
  obtain ⟨h23, a2⟩ := mem_filter.mp h2
  obtain ⟨h33, a3⟩ := mem_filter.mp h3
  obtain ⟨s0, c0⟩ := mem_powersetCard.mp h03
  obtain ⟨s1, c1⟩ := mem_powersetCard.mp h13
  obtain ⟨s2, c2⟩ := mem_powersetCard.mp h23
  obtain ⟨s3, c3⟩ := mem_powersetCard.mp h33
  have col02 : c T0 = c T2 := e01.2.2.2.1.trans e12.2.2.2.1
  have col13 : c T1 = c T3 := e12.2.2.2.1.trans e23.2.2.2.1
  have i02 : (T0 ∩ T2).card ≠ 2 := by
    intro hi
    exact not02 ⟨a0, a2, n02, col02, hi⟩
  have i13 : (T1 ∩ T3).card ≠ 2 := by
    intro hi
    exact not13 ⟨a1, a3, n13, col13, hi⟩
  obtain ⟨b, d₁, d₂, e,
      ab, ac, ad, ae, bc, bd, be, cd, ce, de, eq0, eq1, eq2, eq3⟩ :=
    triangle_cycle_labels a T0 T1 T2 T3 c0 c1 c2 c3 a0 a1 a2 a3
      n02 n13 i02 i13
      e01.2.2.2.2 e12.2.2.2.2 e23.2.2.2.2 e30.2.2.2.2
  have members : ({a,b,d₁,d₂,e} : Finset ℝ²) ⊆ X := by
    intro x hx
    apply (union_subset s0 s2)
    rw [eq0, eq2]
    simp only [mem_union, mem_insert, mem_singleton] at hx ⊢
    tauto
  have circ0 : OnCircleOfRadius T0 (c T0) :=
    (track T0 s0 c0 (c T0)).mp rfl
  have circ1 : OnCircleOfRadius T1 (c T0) :=
    (track T1 s1 c1 (c T0)).mp e01.2.2.2.1.symm
  have circ2 : OnCircleOfRadius T2 (c T0) :=
    (track T2 s2 c2 (c T0)).mp col02.symm
  have circ3 : OnCircleOfRadius T3 (c T0) :=
    (track T3 s3 c3 (c T0)).mp e30.2.2.2.1
  have data := four_cycle_counting_data (r := c T0) gp c track members
    ab ac ad ae bc bd be cd ce de
    (by simpa only [eq0] using circ0)
    (by simpa only [eq1] using circ1)
    (by simpa only [eq2] using circ2)
    (by simpa only [eq3] using circ3)
  have deletion := labelled_opposite_erasure ab ac ad ae
  have ringeq : W08FourCycleFiberCount.ring (a, (T0, T2)) =
      ({b,d₁,d₂,e} : Finset ℝ²) := by
    dsimp only [W08FourCycleFiberCount.ring]
    rw [eq0, eq2]
    exact deletion.2.2
  have left : T0.erase a = {b,d₁} := by
    rw [eq0]
    exact deletion.1
  have right : T2.erase a = {d₂,e} := by
    rw [eq2]
    exact deletion.2.1
  refine ⟨ha, a0, a2, ?_, ?_, ?_⟩
  · rw [ringeq]
    exact data.1
  · change (T0.erase a, T2.erase a) ∈
      orderedUnequalPairs (W08FourCycleFiberCount.ring (a, (T0, T2))) pointSum
    rw [ringeq, left, right]
    exact data.2.1
  · rw [ringeq]
    exact data.2.2

/-- The actual source-graph correction has at most four flags per ring/apex
key and 33 apices per actual two-pair four-set. -/
theorem doublePairTotal_le_132 (X : Finset ℝ²) (c : Finset ℝ² → ℝ)
    (hX : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r,
      c T = r ↔ OnCircleOfRadius T r)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r,
      ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2) :
    doublePairTotal X c ≤ 132 * (twoPairFourSets X c).card := by
  have hC : twoPairFourSets X c ⊆ X.powersetCard 4 := filter_subset _ _
  have bound := card_le_132 X (twoPairFourSets X c) pointSum
    (doubleFlags X c) hX hC
    (fun f hf => doubleFlag_admissible X c gp track edges hf)
  rw [doubleFlags_card] at bound
  exact bound

end W08GeometricBadPairs
/- END frozen module GeometricBadPairs -/

/- BEGIN frozen module FiniteFiberPacking; SHA256 2907bb97ee807f8058b9a3a7e228e43b9f46338796362e1c9adb2d2d9e73f5e3 -/
/-
# Sharp finite packing for the Erdős 827 radius fibers

AUTHOR-PREPARED DRAFT. UNCOMPILED.
No Lean elaboration, kernel verification, or axiom audit has run here.

The ordinary proof is in ../residual/PARTITION.md, frozen SHA256
f0491e554f6147e00f907265b54c29895e7f4c63ee9152e4d6113ce82ea54333.

The conclusions below concern actual finite sums and actual color fibers.
The desired packing inequality is never an input hypothesis. The only
numerical fiber hypotheses are total mass 630 and the individual cap 36.
No restriction is imposed on the number of fibers larger than 12.

All finite arithmetic uses ordinary proof-producing tactics. There is no
`sorry`, `axiom`, `unsafe`, or `native_decide` declaration or invocation.
-/

namespace Round2Packing

open Finset
open scoped BigOperators

section Numerical

variable {ι : Type*} [DecidableEq ι]

/-- The local loss: thin-fiber slack or dense-fiber unused capacity. -/
def gap12 (m : ℕ) : ℕ :=
  if m ≤ 12 then m * (12 - m) else 864 - m * (m - 12)

/-- The two-residue step behind the sharp thin-fiber partition bound. -/
private lemma thin_merge12 {x y : ℕ} (hx : x < 12) (hy : y ≤ 12) :
    ((x + y) % 12) * (12 - (x + y) % 12) ≤
      x * (12 - x) + y * (12 - y) := by
  interval_cases x <;> interval_cases y <;> norm_num

/-- The exact residue obstruction for any finite collection of thin fibers.
The ordinary sharpness/equality proof is given in PARTITION.md. -/
theorem thin_deficit_mod (s : Finset ι) (m : ι → ℕ)
    (hm : ∀ i ∈ s, m i ≤ 12) :
    ((∑ i ∈ s, m i) % 12) * (12 - (∑ i ∈ s, m i) % 12) ≤
      ∑ i ∈ s, m i * (12 - m i) := by
  classical
  revert hm
  induction s using Finset.induction_on with
  | empty =>
      intro hm
      simp
  | @insert a s ha ih =>
      intro hm
      have hma : m a ≤ 12 := hm a (Finset.mem_insert_self a s)
      have hms : ∀ i ∈ s, m i ≤ 12 := by
        intro i hi
        exact hm i (Finset.mem_insert_of_mem hi)
      have hrec := ih hms
      have hmerge := thin_merge12
        (x := (∑ i ∈ s, m i) % 12) (y := m a)
        (Nat.mod_lt _ (by norm_num)) hma
      have hmod : (m a + ∑ i ∈ s, m i) % 12 =
          ((∑ i ∈ s, m i) % 12 + m a) % 12 := by
        omega
      simp only [Finset.sum_insert ha]
      rw [hmod]
      omega

private lemma thin_cell_identity {m : ℕ} (hm : m ≤ 12) :
    m * (m - 1) + m * (12 - m) = 11 * m := by
  interval_cases m <;> norm_num

/-- The sharp upper bound for the quadratic partner sum of thin fibers.
The remainder is retained rather than discarded. -/
theorem thin_partner_bound (s : Finset ι) (m : ι → ℕ)
    (hm : ∀ i ∈ s, m i ≤ 12) :
    (∑ i ∈ s, m i * (m i - 1)) ≤
      132 * ((∑ i ∈ s, m i) / 12) +
        ((∑ i ∈ s, m i) % 12) * (((∑ i ∈ s, m i) % 12) - 1) := by
  classical
  let M := ∑ i ∈ s, m i
  have hsum :
      (∑ i ∈ s, m i * (m i - 1)) +
        (∑ i ∈ s, m i * (12 - m i)) = 11 * M := by
    calc
      _ = ∑ i ∈ s, (m i * (m i - 1) + m i * (12 - m i)) := by
        rw [Finset.sum_add_distrib]
      _ = ∑ i ∈ s, 11 * m i := by
        apply Finset.sum_congr rfl
        intro i hi
        exact thin_cell_identity (hm i hi)
      _ = 11 * M := by rw [← Finset.mul_sum]
  have hdef := thin_deficit_mod s m hm
  change M % 12 * (12 - M % 12) ≤
    ∑ i ∈ s, m i * (12 - m i) at hdef
  have hr : M % 12 < 12 := Nat.mod_lt _ (by norm_num)
  have hcell := thin_cell_identity (m := M % 12) (by omega)
  have hdiv : M = 12 * (M / 12) + M % 12 := by omega
  change (∑ i ∈ s, m i * (m i - 1)) ≤
    132 * (M / 12) + M % 12 * (M % 12 - 1)
  omega

private lemma partner_gap_identity {m : ℕ} (hm : m ≤ 36) :
    m * (m - 1) + gap12 m =
      11 * m + 864 * (if 13 ≤ m then 1 else 0) := by
  interval_cases m <;> norm_num [gap12]

private lemma dense_partial_gap_ge {m : ℕ} (hlo : 13 ≤ m) (hhi : m ≤ 35) :
    59 ≤ gap12 m := by
  interval_cases m <;> norm_num [gap12]

/-- Every mass-630 family with cap 36 has at least 36 total packing loss.
This allows arbitrarily many dense fibers. -/
theorem gap_sum_ge_36 (s : Finset ι) (m : ι → ℕ)
    (hmass : ∑ i ∈ s, m i = 630)
    (hm : ∀ i ∈ s, m i ≤ 36) :
    36 ≤ ∑ i ∈ s, gap12 (m i) := by
  classical
  by_cases hpartial : ∃ i ∈ s, 13 ≤ m i ∧ m i ≤ 35
  · obtain ⟨i, hi, hlo, hhi⟩ := hpartial
    have hone := dense_partial_gap_ge hlo hhi
    have hsum : gap12 (m i) ≤ ∑ j ∈ s, gap12 (m j) :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (gap12 (m j))) hi
    omega
  · have shape : ∀ i ∈ s, m i ≤ 12 ∨ m i = 36 := by
      intro i hi
      have hcap := hm i hi
      have hnot : ¬ (13 ≤ m i ∧ m i ≤ 35) := by
        intro h
        exact hpartial ⟨i, hi, h⟩
      omega
    let u : ι → ℕ := fun i => if m i ≤ 12 then m i else 0
    let z : ι → ℕ := fun i => if m i ≤ 12 then 0 else 1
    have hu : ∀ i ∈ s, u i ≤ 12 := by
      intro i hi
      dsimp [u]
      split_ifs with h
      · exact h
      · omega
    have hcell : ∀ i ∈ s, u i + 36 * z i = m i := by
      intro i hi
      rcases shape i hi with h | h
      · simp [u, z, h]
      · norm_num [u, z, h]
    have hgap : ∀ i ∈ s, gap12 (m i) = u i * (12 - u i) := by
      intro i hi
      rcases shape i hi with h | h
      · simp [gap12, u, h]
      · norm_num [gap12, u, h]
    have htotal : (∑ i ∈ s, u i) + 36 * (∑ i ∈ s, z i) = 630 := by
      calc
        _ = ∑ i ∈ s, (u i + 36 * z i) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
        _ = ∑ i ∈ s, m i := Finset.sum_congr rfl hcell
        _ = 630 := hmass
    have hmod : (∑ i ∈ s, u i) % 12 = 6 := by omega
    have hthin := thin_deficit_mod s u hu
    rw [hmod] at hthin
    norm_num at hthin
    calc
      36 ≤ ∑ i ∈ s, u i * (12 - u i) := hthin
      _ = ∑ i ∈ s, gap12 (m i) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact (hgap i hi).symm

/-- Numerical packing for a genuine finite family of fiber sizes.
No restriction on how many fibers are dense is assumed. -/
theorem numerical_packing (s : Finset ι) (m : ι → ℕ)
    (hmass : ∑ i ∈ s, m i = 630)
    (hm : ∀ i ∈ s, m i ≤ 36) :
    (∑ i ∈ s, m i * (m i - 1)) ≤
      6894 + 864 * (s.filter (fun i => 13 ≤ m i)).card := by
  classical
  have hgap := gap_sum_ge_36 s m hmass hm
  have hid :
      (∑ i ∈ s, m i * (m i - 1)) + (∑ i ∈ s, gap12 (m i)) =
        11 * (∑ i ∈ s, m i) +
          864 * (s.filter (fun i => 13 ≤ m i)).card := by
    calc
      _ = ∑ i ∈ s, (m i * (m i - 1) + gap12 (m i)) := by
        rw [Finset.sum_add_distrib]
      _ = ∑ i ∈ s, (11 * m i + 864 * (if 13 ≤ m i then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact partner_gap_identity (hm i hi)
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.card_filter]
  rw [hmass] at hid
  omega

end Numerical

section Fibers

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

def colorFiber (s : Finset α) (c : α → β) (r : β) : Finset α :=
  s.filter (fun x => c x = r)

/- Regroup an actual sum over items by its actual color fibers. -/
omit [DecidableEq α] in
theorem sum_by_color_fibers (s : Finset α) (c : α → β) (w : β → ℕ) :
    (∑ x ∈ s, w (c x)) =
      ∑ r ∈ s.image c, (colorFiber s c r).card * w r := by
  classical
  calc
    _ = ∑ x ∈ s, ∑ r ∈ s.image c, if r = c x then w r else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      have hc : c x ∈ s.image c := Finset.mem_image_of_mem c hx
      simp [hc]
    _ = ∑ r ∈ s.image c, ∑ x ∈ s, if r = c x then w r else 0 := by
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r hr
      calc
        _ = ∑ x ∈ s.filter (fun x => c x = r), w r := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro x hx
          simp only [eq_comm]
        _ = (colorFiber s c r).card * w r := by
          simp only [colorFiber, Finset.sum_const, smul_eq_mul]

/- Actual fiber sizes partition the item count. -/
omit [DecidableEq α] in
theorem sum_colorFiber_card (s : Finset α) (c : α → β) :
    (∑ r ∈ s.image c, (colorFiber s c r).card) = s.card := by
  have h := sum_by_color_fibers s c (fun _ => 1)
  simpa only [Finset.sum_const, smul_eq_mul, mul_one] using h.symm

/- The universal 6894+864K bound for actual color fibers of 630 items.
The left side is the item-indexed partner count used by the original source. -/
omit [DecidableEq α] in
theorem fiber_partner_bound (s : Finset α) (c : α → β)
    (hcard : s.card = 630)
    (hcap : ∀ r ∈ s.image c, (colorFiber s c r).card ≤ 36) :
    (∑ x ∈ s, ((colorFiber s c (c x)).card - 1)) ≤
      6894 + 864 * ((s.image c).filter
        (fun r => 13 ≤ (colorFiber s c r).card)).card := by
  classical
  have hmass : (∑ r ∈ s.image c, (colorFiber s c r).card) = 630 :=
    (sum_colorFiber_card s c).trans hcard
  calc
    _ = ∑ r ∈ s.image c,
        (colorFiber s c r).card * ((colorFiber s c r).card - 1) :=
      sum_by_color_fibers s c (fun r => (colorFiber s c r).card - 1)
    _ ≤ _ := numerical_packing (s.image c)
      (fun r => (colorFiber s c r).card) hmass hcap

/- The summed partner-count bound on 37 actual families of 630 items.
The dense-pair count is the sum of the actual dense-color cardinalities. -/
omit [DecidableEq α] in
theorem family_partner_bound_37 {κ : Type*} [DecidableEq κ]
    (V : Finset κ) (s : κ → Finset α) (c : κ → α → β)
    (hV : V.card = 37)
    (hcard : ∀ a ∈ V, (s a).card = 630)
    (hcap : ∀ a ∈ V, ∀ r ∈ (s a).image (c a),
      (colorFiber (s a) (c a) r).card ≤ 36) :
    (∑ a ∈ V, ∑ x ∈ s a,
      ((colorFiber (s a) (c a) (c a x)).card - 1)) ≤
      255078 + 864 * (∑ a ∈ V,
        (((s a).image (c a)).filter
          (fun r => 13 ≤ (colorFiber (s a) (c a) r).card)).card) := by
  classical
  calc
    _ ≤ ∑ a ∈ V, (6894 + 864 *
        (((s a).image (c a)).filter
          (fun r => 13 ≤ (colorFiber (s a) (c a) r).card)).card) := by
      apply Finset.sum_le_sum
      intro a ha
      exact fiber_partner_bound (s a) (c a) (hcard a ha) (hcap a ha)
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hV,
        ← Finset.mul_sum]

end Fibers

end Round2Packing

/- Author-prepared, root-qualified exact-statement guards.
These guards are uncompiled, just like the source above. -/

section AuthorPreparedGuards

open Finset
open scoped BigOperators

example {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (c : α → β) (hcard : s.card = 630)
    (hcap : ∀ r ∈ s.image c,
      (s.filter (fun x => c x = r)).card ≤ 36) :
    (∑ x ∈ s, ((s.filter (fun y => c y = c x)).card - 1)) ≤
      6894 + 864 * ((s.image c).filter
        (fun r => 13 ≤ (s.filter (fun x => c x = r)).card)).card := by
  exact _root_.Round2Packing.fiber_partner_bound s c hcard hcap

end AuthorPreparedGuards
/- END frozen module FiniteFiberPacking -/

/- BEGIN frozen module DenseRadiusPacking; SHA256 cce50b53ddff922eb69d27ef8a335285c9626caa5e69d1b1eaf8962082a46fb7 -/
/-
# Pack the actual radius fibers and transport the exact H2 uniqueness condition

Complete local proof-source candidate, UNCOMPILED. This file applies the finite
packing theorem to the original R3 triangle families. Its cap of 36 comes from
the original fixed-chord argument. The uniqueness bound uses the geometric
fan predicate appearing literally in the registered H2 child.

The number counted here is the total number of dense vertex-radius pairs;
several dense radii at one vertex are counted separately.
-/

namespace W08DenseRadiusPacking
open Finset OMA.DenseMany W08ExcessCounting
open scoped Classical

variable {α : Type*} [DecidableEq α]

noncomputable def denseColors (X : Finset α) (c : Finset α → ℝ)
    (a : α) : Finset ℝ :=
  ((vertexTriangles X a).image c).filter
    (fun r => 13 ≤ ((vertexTriangles X a).filter (fun T => c T = r)).card)

noncomputable def densePairs (X : Finset α) (c : Finset α → ℝ) : ℕ :=
  ∑ a ∈ X, (denseColors X c a).card

/-- Deleting the apex injects the actual colored triangle fiber into the
actual colored two-point fan. This is the original source's injection. -/
theorem fiber_le_coloredFan (X : Finset α) (c : Finset α → ℝ)
    (a : α) (r : ℝ) :
    ((vertexTriangles X a).filter (fun T => c T = r)).card ≤
      (((X.erase a).powersetCard 2).filter
        (fun B => c (insert a B) = r)).card := by
  simpa only [vertexTriangles, singleton_subset_iff] using
    (vertex_fiber X c a r
      ((((X.erase a).powersetCard 2).filter
        (fun B => c (insert a B) = r)).card) le_rfl)

/-- The full packing bound, summed over the actual 37 vertex families. No
uniqueness assumption is used; the count includes all dense colors. -/
theorem neighborMass_le_densePairs (X : Finset α) (c : Finset α → ℝ)
    (hX : X.card = 37)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r,
      ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2) :
    neighborMass X c ≤ 255078 + 864 * densePairs X c := by
  have hcard : ∀ a ∈ X, (vertexTriangles X a).card = 630 := by
    intro a ha
    exact Gv_card X hX ha
  have hcap : ∀ a ∈ X, ∀ r ∈ (vertexTriangles X a).image c,
      (Round2Packing.colorFiber (vertexTriangles X a) c r).card ≤ 36 := by
    intro a ha r _
    exact (fiber_le_coloredFan X c a r).trans (fan_le X c hX edges ha r)
  have fiber_eq (a : α) (r : ℝ) :
      Round2Packing.colorFiber (vertexTriangles X a) c r =
        (vertexTriangles X a).filter (fun t => c t = r) := by
    ext t
    simp only [Round2Packing.colorFiber, mem_filter]
  have dense_eq (a : α) : (((vertexTriangles X a).image c).filter
        (fun r => 13 ≤ (Round2Packing.colorFiber (vertexTriangles X a) c r).card)) =
        denseColors X c a := by
    ext r
    simp only [denseColors, mem_filter, fiber_eq]
  have fiber_mult (a : α) (g : Finset α) :
      (Round2Packing.colorFiber (vertexTriangles X a) c (c g)).card =
        fiberMultiplicity X c a g := by
    unfold fiberMultiplicity
    rw [fiber_eq]
  simpa only [neighborMass, densePairs, dense_eq, fiber_mult] using
    (Round2Packing.family_partner_bound_37 X (vertexTriangles X)
      (fun _ => c) hX hcard hcap)

section Geometry

open EuclideanGeometry Erdos827

/-- On each actual two-point fan, the chosen coloring agrees with the exact
geometric predicate in R3.H2. -/
theorem coloredFan_eq_geometricFan (X : Finset ℝ²) (c : Finset ℝ² → ℝ)
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r,
      c T = r ↔ OnCircleOfRadius T r)
    (a : ℝ²) (ha : a ∈ X) (r : ℝ) :
    (((X.erase a).powersetCard 2).filter (fun B => c (insert a B) = r)) =
      (((X.erase a).powersetCard 2).filter
        (fun B => OnCircleOfRadius (insert a B) r)) := by
  apply filter_congr
  intro B hB
  obtain ⟨sub, sz⟩ := mem_powersetCard.mp hB
  have an : a ∉ B := fun h => notMem_erase a X (sub h)
  exact track _ (insert_subset ha (sub.trans (erase_subset ..)))
    (by simp [an, sz]) r

theorem denseColor_geometric (X : Finset ℝ²) (c : Finset ℝ² → ℝ)
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r,
      c T = r ↔ OnCircleOfRadius T r)
    (a : ℝ²) (ha : a ∈ X) (r : ℝ) (hr : r ∈ denseColors X c a) :
    13 ≤ (((X.erase a).powersetCard 2).filter
      (fun B => OnCircleOfRadius (insert a B) r)).card := by
  have hr13 : 13 ≤ ((vertexTriangles X a).filter (fun T => c T = r)).card :=
    (mem_filter.mp hr).2
  have bound := fiber_le_coloredFan X c a r
  rw [coloredFan_eq_geometricFan X c track a ha r] at bound
  exact hr13.trans bound

/-- The registered H2 uniqueness hypothesis bounds each actual dense-color
set by one, without using the excess or dense-vertex hypotheses of H2. -/
theorem denseColors_card_le_one (X : Finset ℝ²) (c : Finset ℝ² → ℝ)
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r,
      c T = r ↔ OnCircleOfRadius T r)
    (unique : ∀ a ∈ X, ∀ r s : ℝ,
      13 ≤ (((X.erase a).powersetCard 2).filter
        (fun B => OnCircleOfRadius (insert a B) r)).card →
      13 ≤ (((X.erase a).powersetCard 2).filter
        (fun B => OnCircleOfRadius (insert a B) s)).card → r = s)
    (a : ℝ²) (ha : a ∈ X) :
    (denseColors X c a).card ≤ 1 := by
  apply card_le_one.mpr
  intro r hr s hs
  exact unique a ha r s (denseColor_geometric X c track a ha r hr)
    (denseColor_geometric X c track a ha s hs)

theorem densePairs_le_card_of_unique (X : Finset ℝ²) (c : Finset ℝ² → ℝ)
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r,
      c T = r ↔ OnCircleOfRadius T r)
    (unique : ∀ a ∈ X, ∀ r s : ℝ,
      13 ≤ (((X.erase a).powersetCard 2).filter
        (fun B => OnCircleOfRadius (insert a B) r)).card →
      13 ≤ (((X.erase a).powersetCard 2).filter
        (fun B => OnCircleOfRadius (insert a B) s)).card → r = s) :
    densePairs X c ≤ X.card := by
  calc
    densePairs X c = ∑ a ∈ X, (denseColors X c a).card := rfl
    _ ≤ ∑ a ∈ X, 1 := by
      apply sum_le_sum
      intro a ha
      exact denseColors_card_le_one X c track unique a ha
    _ = X.card := by simp

end Geometry
end W08DenseRadiusPacking
/- END frozen module DenseRadiusPacking -/

/- BEGIN frozen module ExcessGeometry; SHA256 fb28db0920849215a4c5ec5d1f2cfb2f002fbc35ab0e9ae18885574a50268682 -/
/-
# The sharpened excess bound for the actual circumradius configuration

Complete local proof source; UNCOMPILED. No Lean runtime is available here.
The input is precisely a 37-point set in the original general position with
no five-point subset having distinct circumradii. The theorem constructs the
existing radius coloring, derives the actual counting budgets, applies the
proved-in-source global four-face classification, and transports back to
explicit geometric finite sets.

The original R3 geometric excess is reproduced by `geometricExcess`; its
truncated summands and its ordered collision relation are unchanged.
The normalized geometric helper imported transitively by GlobalCollisionIdentity
replaces the frozen GeometricFaceClosure module. Do not import both helpers:
they intentionally declare the same W08GeometricFaces names.
-/
namespace W08ExcessGeometry
open Erdos827 EuclideanGeometry Finset
open W08ExcessCounting W08CollisionFibers
open scoped Classical

/-- The exact radius relation inside the original R3 excess expression. -/
noncomputable def geometricFiber (X : Finset ℝ²) (a : ℝ²) (T : Finset ℝ²) :
    Finset (Finset ℝ²) :=
  (X.powersetCard 3).filter (fun U => a ∈ U ∧
    ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)

noncomputable def geometricExcess (X : Finset ℝ²) : ℕ :=
  ∑ a ∈ X, ∑ T ∈ vertexTriangles X a, ((geometricFiber X a T).card - 12)

noncomputable def geometricSlack (X : Finset ℝ²) : ℕ :=
  ∑ a ∈ X, ∑ T ∈ vertexTriangles X a, (12 - (geometricFiber X a T).card)

/-- Ordered distinct triangle pairs sharing an edge and a circumradius. -/
noncomputable def geometricCollisionPairs (X : Finset ℝ²) :
    Finset (Finset ℝ² × Finset ℝ²) :=
  (X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun uv =>
    uv.2 ≠ uv.1 ∧
    (∃ r, OnCircleOfRadius uv.1 r ∧ OnCircleOfRadius uv.2 r) ∧
    (uv.1 ∩ uv.2).card = 2)

noncomputable def geometricCollisionFiber (X Q : Finset ℝ²) :
    Finset (Finset ℝ² × Finset ℝ²) :=
  (geometricCollisionPairs X).filter (fun uv => uv.1 ∪ uv.2 = Q)

/-- Exactly four ordered equal-radius pairs among the four faces. The proved
geometric classification identifies this with the two-pair partition. -/
noncomputable def geometricTwoPairFourSets (X : Finset ℝ²) :
    Finset (Finset ℝ²) :=
  (X.powersetCard 4).filter (fun Q => (geometricCollisionFiber X Q).card = 4)

/-- Four-sets all of whose triangular faces have the same circumradius. -/
noncomputable def geometricMonoFourSets (X : Finset ℝ²) : Finset (Finset ℝ²) :=
  (X.powersetCard 4).filter (fun Q =>
    ∀ T ∈ Q.powersetCard 3, ∀ U ∈ Q.powersetCard 3,
      ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)

lemma same_radius_iff_color_eq (X : Finset ℝ²) (c : Finset ℝ² → ℝ)
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r,
      c T = r ↔ OnCircleOfRadius T r)
    (T : Finset ℝ²) (hT : T ∈ X.powersetCard 3)
    (U : Finset ℝ²) (hU : U ∈ X.powersetCard 3) :
    (∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r) ↔ c U = c T := by
  obtain ⟨tx, t3⟩ := mem_powersetCard.mp hT
  obtain ⟨ux, u3⟩ := mem_powersetCard.mp hU
  constructor
  · rintro ⟨r, hrT, hrU⟩
    exact ((track U ux u3 r).mpr hrU).trans ((track T tx t3 r).mpr hrT).symm
  · intro h
    exact ⟨c T, (track T tx t3 (c T)).mp rfl, (track U ux u3 (c T)).mp h⟩

lemma geometricFiber_eq (X : Finset ℝ²) (c : Finset ℝ² → ℝ)
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r,
      c T = r ↔ OnCircleOfRadius T r)
    (a : ℝ²) (T : Finset ℝ²) (hT : T ∈ X.powersetCard 3) :
    geometricFiber X a T = (vertexTriangles X a).filter (fun U => c U = c T) := by
  ext U
  simp only [geometricFiber, vertexTriangles, mem_filter]
  constructor
  · rintro ⟨hU, aU, h⟩
    exact ⟨⟨hU, aU⟩, (same_radius_iff_color_eq X c track T hT U hU).mp h⟩
  · rintro ⟨⟨hU, aU⟩, h⟩
    exact ⟨hU, aU, (same_radius_iff_color_eq X c track T hT U hU).mpr h⟩

lemma geometricExcess_eq (X : Finset ℝ²) (c : Finset ℝ² → ℝ)
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r,
      c T = r ↔ OnCircleOfRadius T r) :
    geometricExcess X = excess X c := by
  unfold geometricExcess excess
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro T hT
  unfold fiberMultiplicity
  rw [geometricFiber_eq X c track a T (mem_filter.mp hT).1]

lemma geometricSlack_eq (X : Finset ℝ²) (c : Finset ℝ² → ℝ)
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r,
      c T = r ↔ OnCircleOfRadius T r) :
    geometricSlack X = fiberSlack X c := by
  unfold geometricSlack fiberSlack
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro T hT
  unfold fiberMultiplicity
  rw [geometricFiber_eq X c track a T (mem_filter.mp hT).1]

lemma geometricCollisionPairs_eq (X : Finset ℝ²) (c : Finset ℝ² → ℝ)
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r,
      c T = r ↔ OnCircleOfRadius T r) :
    geometricCollisionPairs X = collisionPairs X c := by
  unfold geometricCollisionPairs collisionPairs
  apply filter_congr
  intro uv huv
  obtain ⟨hT, hU⟩ := mem_product.mp huv
  rw [same_radius_iff_color_eq X c track uv.1 hT uv.2 hU]

lemma geometricTwoPairFourSets_eq (X : Finset ℝ²) (c : Finset ℝ² → ℝ)
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r,
      c T = r ↔ OnCircleOfRadius T r) :
    geometricTwoPairFourSets X = twoPairFourSets X c := by
  unfold geometricTwoPairFourSets geometricCollisionFiber
  rw [geometricCollisionPairs_eq X c track]
  rfl

lemma geometricMonoFourSets_eq (X : Finset ℝ²) (c : Finset ℝ² → ℝ)
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r,
      c T = r ↔ OnCircleOfRadius T r) :
    geometricMonoFourSets X = monoFourSets X c := by
  unfold geometricMonoFourSets monoFourSets
  apply filter_congr
  intro Q hQ
  have lift : ∀ T ∈ Q.powersetCard 3, T ∈ X.powersetCard 3 := by
    intro T hT
    obtain ⟨tq, t3⟩ := mem_powersetCard.mp hT
    exact mem_powersetCard.mpr ⟨tq.trans (mem_powersetCard.mp hQ).1, t3⟩
  constructor
  · intro h T hT U hU
    exact ((same_radius_iff_color_eq X c track T (lift T hT) U (lift U hU)).mp
      (h T hT U hU)).symm
  · intro h T hT U hU
    exact (same_radius_iff_color_eq X c track T (lift T hT) U (lift U hU)).mpr
      (h T hT U hU).symm

/-- The same injectivity-to-geometry transport used by the original R3 main
proof. This retains its full `HasDistinctCircumradii` predicate. -/
lemma hasDistinctCircumradii_of_injective (X : Finset ℝ²) (c : Finset ℝ² → ℝ)
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r,
      c T = r ↔ OnCircleOfRadius T r)
    (Y : Finset ℝ²) (yx : Y ⊆ X)
    (injective : Set.InjOn c (Y.powersetCard 3 : Set (Finset ℝ²))) :
    HasDistinctCircumradii Y := by
  intro T ty U uy st su ne r hr hs
  apply ne
  exact injective
    (mem_powersetCard.mpr ⟨ty, st⟩)
    (mem_powersetCard.mpr ⟨uy, su⟩)
    (((track T (Subset.trans ty yx) st r).mpr hr).trans
      ((track U (Subset.trans uy yx) su r).mpr hs).symm)

end W08ExcessGeometry
/- END frozen module ExcessGeometry -/

/- BEGIN frozen module DensePairArithmetic; SHA256 1ea0fcde8354971964dbeee0475b20703e8c873418ccb90ecd90ae648f1d5e44 -/
/-
# Arithmetic composition for the dense-pair lower bound

Complete source; UNCOMPILED. This module is deliberately only arithmetic.
Its inputs must be supplied by the actual counting, geometry and packing
theorems in the target assembly. It is not a substitute for those theorems
and does not state or claim the Erdős H2 target.
-/
namespace W08DensePairArithmetic

/-- The final linear elimination, after every count has been independently
derived from the actual finite geometric configuration. -/
theorem dense_pair_mass_lower
    (E A d d22 d4 Phi B N K : ℕ)
    (shadow : 389277 ≤ E + 25 * d)
    (vertex : 2 * E + 4 * A + Phi ≤ N + 23310 + 12 * d4)
    (cap : A ≤ 22644)
    (collision : A = 2 * d + 2 * d22 + 10 * d4)
    (profile : 21978 ≤ Phi + 2 * (22644 - A) + 12 * d4 + B)
    (bad_pairs : B ≤ 132 * d22)
    (packing : N ≤ 255078 + 864 * K) :
    32967 ≤ 864 * K := by
  let delta := 22644 - A
  have hdelta : delta + A = 22644 := Nat.sub_add_cancel cap
  have first : 24642 + 21 * delta + 50 * d22 + 238 * d4 + Phi ≤ 864 * K := by
    omega
  have second : 46620 + 19 * delta + 226 * d4 ≤ 864 * K + 82 * d22 := by
    omega
  have base : 24642 + 50 * d22 ≤ 864 * K := by omega
  have weighted : 132 * 32967 ≤ 132 * (864 * K) := by omega
  omega

theorem dense_pair_count_lower
    (E A d d22 d4 Phi B N K : ℕ)
    (shadow : 389277 ≤ E + 25 * d)
    (vertex : 2 * E + 4 * A + Phi ≤ N + 23310 + 12 * d4)
    (cap : A ≤ 22644)
    (collision : A = 2 * d + 2 * d22 + 10 * d4)
    (profile : 21978 ≤ Phi + 2 * (22644 - A) + 12 * d4 + B)
    (bad_pairs : B ≤ 132 * d22)
    (packing : N ≤ 255078 + 864 * K) :
    39 ≤ K := by
  have mass := dense_pair_mass_lower E A d d22 d4 Phi B N K
    shadow vertex cap collision profile bad_pairs packing
  omega

end W08DensePairArithmetic
/- END frozen module DensePairArithmetic -/

/- BEGIN frozen module ExactH2; SHA256 cf25091f51a5f6041991df1d8c28e0020ab388c0e6c46bdebb2a66b17fa3684c -/
/-
# Actual 39-dense-pair theorem and the exact registered R3.H2 target

Complete local proof-source candidate; UNCOMPILED. No Lean runtime is
available here. Every counting, packing and geometric premise in the
arithmetic helper is derived from the actual imported finite configuration.
There is no assumed double-pair bound, graph budget or collision identity.

The final theorem has the literal original registered H2 proposition as
its type. Its excess and dense-vertex hypotheses are accepted unchanged;
the stronger intermediate result does not need those two hypotheses.
H1 and the parent Erdős statement are not conclusions of this module.
-/
namespace W08ExactH2
open Finset EuclideanGeometry Erdos827
open W08ExcessCounting W08CollisionFibers W08NoRainbowGraph W08DenseRadiusPacking
open scoped Classical

/-- Every tracked coloring of an actual no-rainbow GP37 configuration has
at least 32967 units of dense-pair capacity. All numerical inputs are obtained
from the actual finite sets and original geometric hypotheses. -/
theorem no_rainbow_dense_pair_mass (X : Finset ℝ²) (c : Finset ℝ² → ℝ)
    (hX : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r,
      c T = r ↔ OnCircleOfRadius T r)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r,
      ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2)
    (no : ∀ Y ⊆ X, Y.card = 5 → ¬ HasDistinctCircumradii Y) :
    32967 ≤ 864 * densePairs X c := by
  have noColors : ∀ Y ⊆ X, Y.card = 5 →
      ¬ Set.InjOn c (Y.powersetCard 3 : Set (Finset ℝ²)) := by
    intro Y yx y5 inj
    exact no Y yx y5
      (W08ExcessGeometry.hasDistinctCircumradii_of_injective X c track Y yx inj)
  obtain ⟨shadow, vertex, cap, _degreeOne, profile⟩ :=
    W08NoRainbowGraph.no_rainbow_graph_budgets X c hX edges noColors
  obtain ⟨collision, dense_eq⟩ :=
    W08GlobalCollision.geometric_collision_identity X gp c track
  rw [dense_eq] at vertex profile
  have bad_pairs := W08GeometricBadPairs.doublePairTotal_le_132 X c hX gp track edges
  have packing := W08DenseRadiusPacking.neighborMass_le_densePairs X c hX edges
  exact W08DensePairArithmetic.dense_pair_mass_lower
    (cleanFiveSets X c).card
    (collisionPairs X c).card
    (badFourSets X c).card
    (twoPairFourSets X c).card
    (monoFourSets X c).card
    (phiTotal X c)
    (doublePairTotal X c)
    (neighborMass X c)
    (densePairs X c)
    shadow vertex cap collision profile bad_pairs packing

/-- The actual dense vertex-radius pair count is at least 39. Several dense
radii at one vertex are counted separately by densePairs. -/
theorem no_rainbow_dense_pairs (X : Finset ℝ²) (c : Finset ℝ² → ℝ)
    (hX : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r,
      c T = r ↔ OnCircleOfRadius T r)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r,
      ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2)
    (no : ∀ Y ⊆ X, Y.card = 5 → ¬ HasDistinctCircumradii Y) :
    39 ≤ densePairs X c := by
  have mass := no_rainbow_dense_pair_mass X c hX gp track edges no
  omega

/-- The original at-most-one-dense-radius condition already forces a rainbow
five-set. The radius coloring and its fixed-chord cap are constructed here. -/
theorem rainbow_of_unique_dense_radius (X : Finset ℝ²)
    (hX : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (unique : ∀ a ∈ X, ∀ r s : ℝ,
      13 ≤ (((X.erase a).powersetCard 2).filter
        (fun B => OnCircleOfRadius (insert a B) r)).card →
      13 ≤ (((X.erase a).powersetCard 2).filter
        (fun B => OnCircleOfRadius (insert a B) s)).card → r = s) :
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y := by
  by_contra! no
  obtain ⟨c, track, edges⟩ := Erdos827RefinedGeo.radius_coloring X gp
  have lower := no_rainbow_dense_pairs X c hX gp track edges no
  have upper := W08DenseRadiusPacking.densePairs_le_card_of_unique X c track unique
  rw [hX] at upper
  omega

/-- Exact registered child, with all original hypotheses and conclusion. -/
theorem exact_h2 :
    OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3.H2 := by
  intro X hX gp _excess unique _denseVertices
  exact rainbow_of_unique_dense_radius X hX gp unique

/-- A literal type guard against accidentally replacing the registered target. -/
example : OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3.H2 := exact_h2

end W08ExactH2
/- END frozen module ExactH2 -/

theorem OMA.Leaf_R1_H3_R3_H2 : OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3.H2 :=
  W08ExactH2.exact_h2


-- ===== reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.lean =====

-- Reduction Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1 of step Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1
-- Credit: @bnb9001
-- Reused code: the refined count of n_five_le.R1.H3.R3, which itself reuses @ivillar (#4882),
-- @Genbox (#1550), Marcus Buffett (#4926) and @lettucrisp (#25886).

/- # Erdős 827, a vertex with two dense radii: the exact counting inequality and the hull bound

For a pair `B` of points let `p_B` be the number of radii carried by two of the 35 triangles on
`B`, and let the doubled pair deficit be `Def' = Σ_B (34 - 2 p_B)`. The ordered count of
`n_five_le.R1.H3.R3` gives, unless a rainbow five-set exists, `EX ≥ 23310 + 21 Def'`.
Equal radii on a pair `{x, y}` mean `cot ∠xzy = - cot ∠xz'y`, so on a hull edge every
equal-radius class has exactly one obtuse viewer; a point sees at most three hull edges
obtusely (at most one if it is a hull vertex). Hence `38 k ≤ 222 + Def'` for a hull of `k`
vertices (hypothesis H1). H2 is `n_five_le.R1.H3.R3.H1` with both inequalities added. -/

namespace OMA.DenseManyDefH1
open Finset OMA.DenseMany
open scoped Classical
variable {α : Type*} [DecidableEq α]

lemma adj_upper_def (X : Finset α) (c : Finset α → ℝ) (hX : X.card = 37)
    (edges : ∀ B⊆X, B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2) :
    (((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).card + ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card) ≤ 22644 := by
  have sub : ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2)) ⊆ (X.powersetCard 2).biUnion (fun B =>
      ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ ((X.powersetCard 3).filter (B ⊆ ·))).filter
        (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1))) := by
    intro x hx
    obtain ⟨hx, ne, col, int⟩ := mem_filter.mp hx
    obtain ⟨h1, h2⟩ := mem_product.mp hx
    refine mem_biUnion.mpr ⟨x.1 ∩ x.2, mem_powersetCard.mpr
      ⟨inter_subset_left.trans (mem_powersetCard.mp h1).1, int⟩, ?_⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨h1, inter_subset_left⟩,
      mem_filter.mpr ⟨h2, inter_subset_right⟩⟩, ne, col⟩
  have le := (card_le_card sub).trans card_biUnion_le
  have each : ∀ B ∈ X.powersetCard 2, ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card + (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card) = 34 := by
    intro B hB
    obtain ⟨bx, sb⟩ := mem_powersetCard.mp hB
    have := pair_ordered_le X B c hX bx sb (edges B bx sb)
    omega
  have tot : ∑ B ∈ X.powersetCard 2, (((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card + (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card)) = 22644 := by
    rw [sum_congr rfl each, sum_const, card_powersetCard, hX, smul_eq_mul,
      show Nat.choose 37 2 = 666 by decide]
  rw [sum_add_distrib] at tot
  omega

theorem rainbow_def (X : Finset α) (c : Finset α → ℝ) (hX : X.card=37)
    (edges : ∀ B⊆X, B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2)
    (thin : ∑ a ∈ X, ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 12) < 23310 + 21 * ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card)) :
    ∃ Y⊆X, Y.card=5 ∧ Set.InjOn c (Y.powersetCard 3 : Set (Finset α)) := by
  by_contra! no
  set D := (X.powersetCard 4).filter
    (fun Q => ¬ Set.InjOn c (Q.powersetCard 3 : Set (Finset α))) with hD
  set E := (X.powersetCard 5).filter fun Y => ¬ ∃ d∈D, d⊆Y with hEdef
  have dX : D ⊆ X.powersetCard 4 := filter_subset _ _
  have pick (Y : Finset α) (hY : Y ∈ E) :
      ∃ p q : Finset α, p ∈ X.powersetCard 3 ∧ q ∈ X.powersetCard 3 ∧
        c p = c q ∧ (p ∩ q).card = 1 ∧ p ∪ q = Y := by
    obtain ⟨hY5, nod⟩ := mem_filter.mp hY
    obtain ⟨yx, sy⟩ := mem_powersetCard.mp hY5
    have hb := no Y yx sy
    simp only [Set.InjOn, not_forall] at hb
    obtain ⟨p, hp, q, hq, col, ne⟩ := hb
    obtain ⟨py, sp⟩ := mem_powersetCard.mp (mem_coe.mp hp)
    obtain ⟨qy, sq⟩ := mem_powersetCard.mp (mem_coe.mp hq)
    have un : p ∪ q ⊆ Y := union_subset py qy
    have u := card_union_add_card_inter p q
    have le3 : (p ∩ q).card ≤ 2 := by
      by_contra h
      have e1 := eq_of_subset_of_card_le (inter_subset_left (s₁ := p) (s₂ := q)) (by omega)
      have e2 := eq_of_subset_of_card_le (inter_subset_right (s₁ := p) (s₂ := q)) (by omega)
      exact ne (e1.symm.trans e2)
    have not2 : (p ∩ q).card ≠ 2 := by
      intro h2
      apply nod
      refine ⟨p ∪ q, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨un.trans yx, by omega⟩, ?_⟩, un⟩
      intro inj
      exact ne (inj (mem_powersetCard.mpr ⟨subset_union_left, sp⟩)
        (mem_powersetCard.mpr ⟨subset_union_right, sq⟩) col)
    have le5 := card_le_card un
    refine ⟨p, q, mem_powersetCard.mpr ⟨py.trans yx, sp⟩, mem_powersetCard.mpr ⟨qy.trans yx, sq⟩,
      col, by omega, eq_of_subset_of_card_le un (by omega)⟩
  choose! p q pair using pick
  let Ea (a : α) := E.filter (fun Y => a ∈ p Y ∩ q Y)
  have clean : ∀ Y ∈ E, ∀ g ∈ X.powersetCard 3, ∀ h ∈ X.powersetCard 3, g ≠ h → c g = c h →
      (g ∪ h).card = 4 → ¬ g ∪ h ⊆ Y := by
    intro Y hY g hg h hh ne col c4 sub
    obtain ⟨hY5, nod⟩ := mem_filter.mp hY
    apply nod
    refine ⟨g ∪ h, mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨sub.trans (mem_powersetCard.mp hY5).1, c4⟩, ?_⟩, sub⟩
    intro inj
    exact ne (inj (mem_powersetCard.mpr ⟨subset_union_left, (mem_powersetCard.mp hg).2⟩)
      (mem_powersetCard.mpr ⟨subset_union_right, (mem_powersetCard.mp hh).2⟩) col)
  have vb : ∀ a ∈ X, 2 * (Ea a).card + 2 * ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ≤
      ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 1) + 630 +
      ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun g => 2 ≤ (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ∧ ¬ (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))).card := by
    intro a ha
    apply vertex_bound X c hX edges ha (Ea a) p q
    · intro Y hY
      obtain ⟨hYE, aI⟩ := mem_filter.mp hY
      obtain ⟨p3, q3, col, i1, un⟩ := pair Y hYE
      obtain ⟨b, hb⟩ := card_eq_one.mp i1
      rw [hb, mem_singleton] at aI
      rw [← aI] at hb
      exact ⟨p3, q3, col, hb, un⟩
    · intro Y hY
      exact clean Y (mem_filter.mp hY).1
  -- summing over vertices
  have sumE : ∑ a ∈ X, (Ea a).card = E.card := by
    change (∑ a ∈ X, (E.filter (fun Y => a ∈ p Y ∩ q Y)).card) = _
    rw [exchange X E (fun a Y => a ∈ p Y ∩ q Y)]
    rw [card_eq_sum_ones E]
    apply sum_congr rfl
    intro Y hY
    obtain ⟨p3, -, -, i1, -⟩ := pair Y hY
    have : X.filter (fun a => a ∈ p Y ∩ q Y) = p Y ∩ q Y := by
      ext z
      simp only [mem_filter]
      exact ⟨And.right, fun h => ⟨(mem_powersetCard.mp p3).1 (mem_inter.mp h).1, h⟩⟩
    rw [this, i1]
  have sumA : 2 * (((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).card ≤ ∑ a ∈ X, ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card := by
    have step (a : α) : ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card =
        ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x => (a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2))).card := by
      rw [card_filter_prod (X.powersetCard 3) (X.powersetCard 3) ((fun v2ₑ v3ₑ => (a ∈ v2ₑ ∧ a ∈ v3ₑ ∧ v2ₑ ≠ v3ₑ ∧ c v2ₑ = c v3ₑ ∧ (v2ₑ ∩ v3ₑ).card = 2)))]
      rw [← sum_filter_add_sum_filter_not (X.powersetCard 3) (a ∈ ·)]
      have z : ∑ g ∈ (X.powersetCard 3).filter (fun g => ¬ a ∈ g),
          ((X.powersetCard 3).filter ((fun v3ₑ => (a ∈ g ∧ a ∈ v3ₑ ∧ g ≠ v3ₑ ∧ c g = c v3ₑ ∧ (g ∩ v3ₑ).card = 2)))).card = 0 := by
        apply sum_eq_zero
        intro g hg
        apply card_eq_zero.mpr
        apply filter_eq_empty_iff.mpr
        intro x _ h
        exact (mem_filter.mp hg).2 h.1
      rw [z, add_zero]
      apply sum_congr rfl
      intro g hg
      congr 1
      ext x
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.2.1⟩, h.2⟩⟩
    simp only [step]
    rw [exchange X (X.powersetCard 3 ×ˢ X.powersetCard 3) (fun a x => (a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2))]
    rw [card_eq_sum_ones, mul_sum]
    have hsub : (X.powersetCard 3 ×ˢ X.powersetCard 3).filter
        (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2) ⊆
        X.powersetCard 3 ×ˢ X.powersetCard 3 := filter_subset _ _
    refine le_trans ?_ (sum_le_sum_of_subset hsub)
    apply sum_le_sum
    intro x hx
    obtain ⟨hx, ne, col, int⟩ := mem_filter.mp hx
    obtain ⟨h1, -⟩ := mem_product.mp hx
    have : X.filter (fun a => (a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2)) = x.1 ∩ x.2 := by
      ext z
      simp only [mem_filter, mem_inter]
      constructor
      · intro h; exact ⟨h.2.1, h.2.2.1⟩
      · intro h
        exact ⟨(mem_powersetCard.mp h1).1 h.1, h.1, h.2, Ne.symm ne, col.symm, int⟩
    rw [this, int]
    omega
  have sumN : ∑ a ∈ X, ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 1) ≤
      256410 + ∑ a ∈ X, ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 12) := by
    have per (a : α) (ha : a ∈ X) :
        ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 1) ≤
        6930 + ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 12) := by
      calc _ ≤ ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (11 + (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 12)) :=
            sum_le_sum (fun g _ => by omega)
        _ = _ := by rw [sum_add_distrib, sum_const, Gv_card X hX ha, smul_eq_mul]
    calc _ ≤ ∑ a ∈ X, (6930 + ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 12)) :=
          sum_le_sum per
      _ = _ := by rw [sum_add_distrib, sum_const, hX, smul_eq_mul]
  have sumT : ∑ a ∈ X, ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun g => 2 ≤ (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ∧ ¬ (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))).card
      ≤ 16 * (((X.powersetCard 4).filter (fun Q₀ => 6 ≤ ((((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).filter (fun x₁ => x₁.1 ∪ x₁.2 = Q₀)).card))).card := by
    refine le_trans (le_of_eq ?_) (tri_bound X c edges)
    rw [card_filter_prod X (X.powersetCard 3)
      (fun a g => a ∈ g ∧ 2 ≤ (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ∧ ¬ (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))]
    apply sum_congr rfl
    intro a _
    rw [filter_filter]
  have total := sum_le_sum vb
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, hX,
    smul_eq_mul, sumE] at total
  have shadow := shadow_budget X D hX dX
  have parts := card_filter_add_card_filter_not (s := X.powersetCard 5) (fun Y => ∃ d∈D, d⊆Y)
  rw [← hEdef, card_powersetCard, hX, show Nat.choose 37 5 = 435897 by decide] at parts
  have low := adj_lower X c
  rw [← hD] at low
  have up := adj_upper_def X c hX edges
  omega


end OMA.DenseManyDefH1

namespace OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1
open Finset EuclideanGeometry Erdos827
open scoped Classical

/-- Hull lemma: if the convex hull has `k` vertices, twice the pair deficit is at least
`38 k - 222`. The summand for a pair `B` is `34` minus the number of ordered pairs of distinct
triangles through `B` with a common circumradius, that is `2 (17 - p_B)`. -/
def H1 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  38 * (X.filter (fun x => x ∉ convexHull ℝ ((X.erase x : Finset ℝ²) : Set ℝ²))).card ≤
    222 + ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
        ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)

/-- The configurations of `n_five_le.R1.H3.R3.H1` (a vertex with two distinct dense radii), with
the counting inequality `EX ≥ 23310 + 21 * (doubled pair deficit)` and the hull bound
`38 k ≤ 222 + (doubled pair deficit)` added. -/
def H2 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  23310 + 21 * (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
      ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) ≤
    ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
      (((X.powersetCard 3).filter (fun U => a ∈ U ∧
        ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12) →
  38 * (X.filter (fun x => x ∉ convexHull ℝ ((X.erase x : Finset ℝ²) : Set ℝ²))).card ≤
    222 + ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
        ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card) →
  (∃ a ∈ X, ∃ r s : ℝ, r ≠ s ∧
    13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) r)).card ∧
    13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) s)).card) →
  ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

theorem main : H1 → H2 → OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3.H1 := by
  intro hull resid X size gp _big two
  obtain ⟨c, track, cap⟩ := Erdos827RefinedGeo.radius_coloring X gp
  have same : ∀ T ∈ X.powersetCard 3, ∀ U ∈ X.powersetCard 3,
      ((∃ s, OnCircleOfRadius T s ∧ OnCircleOfRadius U s) ↔ c U = c T) := by
    intro T hT U hU
    obtain ⟨tx, t3⟩ := mem_powersetCard.mp hT
    obtain ⟨ux, u3⟩ := mem_powersetCard.mp hU
    constructor
    · rintro ⟨s, hs, hs'⟩
      exact ((track U ux u3 s).mpr hs').trans ((track T tx t3 s).mpr hs).symm
    · intro e
      exact ⟨c T, (track T tx t3 (c T)).mp rfl, (track U ux u3 (c T)).mp e⟩
  have excess : (∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
      (((X.powersetCard 3).filter (fun U => a ∈ U ∧
        ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)) =
      ∑ a ∈ X, ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)),
        (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 12) := by
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro T hT
    obtain ⟨hT3, -⟩ := mem_filter.mp hT
    congr 2
    ext U
    simp only [mem_filter]
    constructor
    · rintro ⟨hU, bU, h⟩
      exact ⟨⟨hU, bU⟩, (same T hT3 U hU).mp h⟩
    · rintro ⟨⟨hU, bU⟩, h⟩
      exact ⟨hU, bU, (same T hT3 U hU).mpr h⟩
  have defeq : (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
        ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) = ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card) := by
    apply sum_congr rfl
    intro B _
    congr 2
    apply filter_congr
    intro x hx
    obtain ⟨h1, h2⟩ := mem_product.mp hx
    rw [same x.1 (mem_filter.mp h1).1 x.2 (mem_filter.mp h2).1]
  by_cases thin : ∑ a ∈ X, ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 12) <
      23310 + 21 * ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card)
  · obtain ⟨Y, yx, sy, injective⟩ := OMA.DenseManyDefH1.rainbow_def X c size cap thin
    refine ⟨Y, yx, sy, ?_⟩
    intro T ty U uy st su ne s hr hs
    apply ne
    exact injective (mem_powersetCard.mpr ⟨ty, st⟩) (mem_powersetCard.mpr ⟨uy, su⟩)
      (((track T (Subset.trans ty yx) st s).mpr hr).trans
        ((track U (Subset.trans uy yx) su s).mpr hs).symm)
  · apply resid X size gp _ (hull X size gp) two
    rw [defeq, excess]
    omega

end OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1


-- ===== proofs/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H1.lean =====

-- Step Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H1: hypothesis H1 of reduction
-- Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1
-- Credit: @bnb9001
--
-- REUSE. chord_sum and reflected_dist are copied from the merged reduction
-- reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R1.lean. The radius colouring
-- (Erdos827RefinedGeo.radius_coloring, after @ivillar #4882 and @Genbox #1550) and
-- OMA.DenseMany.edge_fiber / exchange (after Marcus Buffett #4926 and @lettucrisp #25886)
-- come from the imported reduction n_five_le.R1.H3.R3.

/-
# Hull lemma: twice the pair deficit is at least `38 k - 222`

Let `k` be the number of extreme points. The proof avoids angles entirely.

1. `hull_edge`: separating an extreme point `v` from the hull of the others
   (`geometric_hahn_banach_closed_point`) and maximising a slope gives `w` with all other points
   strictly to the left of `v → w`. Distinct extreme points give distinct pairs `{v, w}`.
2. `one_obtuse`: on such an edge, two triangles of the same circumradius on different circles
   have centres with `o + o' = v + w` (`chord_sum`). The identity
   `Pow(z) |a|^2 = 2 cr(a, z - v) cr(a, o - M)` (with `Pow(z) = (v - z)·(w - z)`) then shows that
   one of the two completions sees `vw` at an obtuse angle. Hence the ordered equal-radius pairs
   through the edge number at most twice the obtuse completions (`ord_le`).
3. `obtuse_count`: a point sees at most three hull edges at an obtuse angle, and at most one if
   it is extreme. Instead of an angle sum, every obtuse sector contains one of `±d, ±Jd` for any
   `d ≠ 0` (`four_dir`, from `dt(a,b)|d|^2 = -(cr(a,d)cr(d,b) + cr(a,Jd)cr(Jd,b))`). The first
   sector contains both `d` and `Jd` for an explicit `d` (`two_dirs`). Sectors of distinct hull
   edges are disjoint (`sector_disjoint`, a four-term identity). For an extreme point the
   separating half-plane also excludes `-d` and `-Jd` (`sector_half`).
4. Summing, `Σ_B (34 - ord_B) ≥ Σ_hull edges (34 - 2 in(e)) ≥ 34 k - 2 (3 (37 - k) + k)
   = 38 k - 222`.
-/

open Erdos827 EuclideanGeometry Finset

namespace OMA.HullLemma

/-- Planar cross product. -/
noncomputable def cr (p q : ℝ²) : ℝ := p 0 * q 1 - p 1 * q 0

/-- Planar dot product. -/
noncomputable def dt (p q : ℝ²) : ℝ := p 0 * q 0 + p 1 * q 1

lemma dist_sq (p q : ℝ²) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]

lemma ext2 {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i
  · exact h0
  · exact h1

lemma sub0 (p q : ℝ²) : (p - q) 0 = p 0 - q 0 := rfl
lemma sub1 (p q : ℝ²) : (p - q) 1 = p 1 - q 1 := rfl

private theorem reflected_dist (p q x : ℝ²) :
    dist (p + q - x) p = dist x q := by
  rw [dist_comm x q, dist_eq_norm, dist_eq_norm]
  congr 1
  abel

/-- Two distinct intersections of two distinct circles of the same radius are
interchanged by the central reflection that interchanges the centers (copied from
`n_five_le.R1.H3.R1`). -/
theorem chord_sum {a b p q : ℝ²} {r : ℝ} (hab : a ≠ b) (hpq : p ≠ q)
    (hap : dist a p = r) (haq : dist a q = r)
    (hbp : dist b p = r) (hbq : dist b q = r) : a + b = p + q := by
  have swap (x : ℝ²) (hx : dist x p = r) (hy : dist x q = r) :
      p + q - x = a ∨ p + q - x = b := by
    apply eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hpq hab hap hbp
      ((reflected_dist p q x).trans hy) haq hbq
    rw [add_comm p q, reflected_dist, hx]
  rcases swap a hap haq with h | h
  · rcases swap b hbp hbq with k | k
    · exact (hab (by rw [← sub_right_inj (a := p+q)]; exact h.trans k.symm)).elim
    · exfalso
      apply hab
      ext i
      have H := congrArg (fun z : ℝ² => z i) h
      have K := congrArg (fun z : ℝ² => z i) k
      change p i + q i - a i = a i at H
      change p i + q i - b i = b i at K
      linarith
  · rw [sub_eq_iff_eq_add] at h
    rw [h, add_comm]

lemma sq_eq_of_dist {p q : ℝ²} {r : ℝ} (h : dist p q = r) :
    (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 = r ^ 2 := by
  rw [← dist_sq, h]

/-- The algebraic core of `one_obtuse`, in coordinates. Here `(o0, o1)` is the centre of the
first circle and the second centre is `v + w - o`. -/
theorem obtuse_real (v0 v1 w0 w1 z0 z1 y0 y1 o0 o1 : ℝ)
    (hvw : (w0 - v0) ^ 2 + (w1 - v1) ^ 2 ≠ 0)
    (hoo : ¬ (o0 = (v0 + w0) / 2 ∧ o1 = (v1 + w1) / 2))
    (e1 : (z0 - o0) ^ 2 + (z1 - o1) ^ 2 = (v0 - o0) ^ 2 + (v1 - o1) ^ 2)
    (e2 : (w0 - o0) ^ 2 + (w1 - o1) ^ 2 = (v0 - o0) ^ 2 + (v1 - o1) ^ 2)
    (e1' : (y0 - (v0 + w0 - o0)) ^ 2 + (y1 - (v1 + w1 - o1)) ^ 2 =
      (v0 - (v0 + w0 - o0)) ^ 2 + (v1 - (v1 + w1 - o1)) ^ 2)
    (sz : 0 < (w0 - v0) * (z1 - v1) - (w1 - v1) * (z0 - v0))
    (sy : 0 < (w0 - v0) * (y1 - v1) - (w1 - v1) * (y0 - v0)) :
    (v0 - z0) * (w0 - z0) + (v1 - z1) * (w1 - z1) < 0 ∨
    (v0 - y0) * (w0 - y0) + (v1 - y1) * (w1 - y1) < 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨p1, p2⟩ := hcon
  have Apos : 0 < (w0 - v0) ^ 2 + (w1 - v1) ^ 2 :=
    lt_of_le_of_ne (by positivity) (Ne.symm hvw)
  have k1 : ((v0 - z0) * (w0 - z0) + (v1 - z1) * (w1 - z1)) * ((w0 - v0) ^ 2 + (w1 - v1) ^ 2) =
      2 * ((w0 - v0) * (z1 - v1) - (w1 - v1) * (z0 - v0)) *
        ((w0 - v0) * (o1 - (v1 + w1) / 2) - (w1 - v1) * (o0 - (v0 + w0) / 2)) := by
    linear_combination ((w0 - v0) ^ 2 + (w1 - v1) ^ 2) * e1 -
      ((z0 - (v0 + w0) / 2) * (w0 - v0) + (z1 - (v1 + w1) / 2) * (w1 - v1) +
        ((w0 - v0) ^ 2 + (w1 - v1) ^ 2) / 2) * e2
  have e2' : (w0 - (v0 + w0 - o0)) ^ 2 + (w1 - (v1 + w1 - o1)) ^ 2 =
      (v0 - (v0 + w0 - o0)) ^ 2 + (v1 - (v1 + w1 - o1)) ^ 2 := by linear_combination (-1 : ℝ) * e2
  have k2 : ((v0 - y0) * (w0 - y0) + (v1 - y1) * (w1 - y1)) * ((w0 - v0) ^ 2 + (w1 - v1) ^ 2) =
      -2 * ((w0 - v0) * (y1 - v1) - (w1 - v1) * (y0 - v0)) *
        ((w0 - v0) * (o1 - (v1 + w1) / 2) - (w1 - v1) * (o0 - (v0 + w0) / 2)) := by
    linear_combination ((w0 - v0) ^ 2 + (w1 - v1) ^ 2) * e1' -
      ((y0 - (v0 + w0) / 2) * (w0 - v0) + (y1 - (v1 + w1) / 2) * (w1 - v1) +
        ((w0 - v0) ^ 2 + (w1 - v1) ^ 2) / 2) * e2'
  set T := (w0 - v0) * (o1 - (v1 + w1) / 2) - (w1 - v1) * (o0 - (v0 + w0) / 2) with hT
  set A := (w0 - v0) ^ 2 + (w1 - v1) ^ 2 with hA
  set C := (w0 - v0) * (z1 - v1) - (w1 - v1) * (z0 - v0) with hC
  set C' := (w0 - v0) * (y1 - v1) - (w1 - v1) * (y0 - v0) with hC'
  have L1 : 0 ≤ ((v0 - z0) * (w0 - z0) + (v1 - z1) * (w1 - z1)) * A := mul_nonneg p1 Apos.le
  have L2 : 0 ≤ ((v0 - y0) * (w0 - y0) + (v1 - y1) * (w1 - y1)) * A := mul_nonneg p2 Apos.le
  have Tnn : 0 ≤ T := by
    by_contra h; push Not at h
    have : 2 * C * T < 0 := mul_neg_of_pos_of_neg (by linarith) h
    linarith
  have Tnp : T ≤ 0 := by
    by_contra h; push Not at h
    have : -2 * C' * T < 0 := mul_neg_of_neg_of_pos (by linarith) h
    linarith
  have T0 : T = 0 := le_antisymm Tnp Tnn
  have N0 : (w0 - v0) * (o0 - (v0 + w0) / 2) + (w1 - v1) * (o1 - (v1 + w1) / 2) = 0 := by
    linear_combination (-1/2 : ℝ) * e2
  have lag : A * ((o0 - (v0 + w0) / 2) ^ 2 + (o1 - (v1 + w1) / 2) ^ 2) =
      ((w0 - v0) * (o0 - (v0 + w0) / 2) + (w1 - v1) * (o1 - (v1 + w1) / 2)) ^ 2 + T ^ 2 := by
    rw [hA, hT]; ring
  rw [N0, T0] at lag
  have lag' : A * ((o0 - (v0 + w0) / 2) ^ 2 + (o1 - (v1 + w1) / 2) ^ 2) = 0 := by
    rw [lag]; ring
  have n0 : (o0 - (v0 + w0) / 2) ^ 2 + (o1 - (v1 + w1) / 2) ^ 2 = 0 := by
    rcases mul_eq_zero.mp lag' with h | h
    · linarith
    · exact h
  have q0 := sq_nonneg (o0 - (v0 + w0) / 2)
  have q1 := sq_nonneg (o1 - (v1 + w1) / 2)
  apply hoo
  constructor
  · have : (o0 - (v0 + w0) / 2) ^ 2 = 0 := by linarith
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    linarith
  · have : (o1 - (v1 + w1) / 2) ^ 2 = 0 := by linarith
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    linarith

/-- On a chord `vw` with both third points strictly on the same side, two triangles of the same
circumradius on different circles: one of the two angles opposite the chord is obtuse. -/
theorem one_obtuse {v w z z' o o' : ℝ²} {r : ℝ} (hvw : v ≠ w) (hoo : o ≠ o')
    (hz : dist z o = r) (hv : dist v o = r) (hw : dist w o = r)
    (hz' : dist z' o' = r) (hv' : dist v o' = r) (hw' : dist w o' = r)
    (sz : 0 < cr (w - v) (z - v)) (sz' : 0 < cr (w - v) (z' - v)) :
    dt (v - z) (w - z) < 0 ∨ dt (v - z') (w - z') < 0 := by
  have cs := chord_sum hvw hoo hv hv' hw hw'
  have c0 : o' 0 = v 0 + w 0 - o 0 := by
    have := congrArg (fun p : ℝ² => p 0) cs; simp only [PiLp.add_apply] at this; linarith
  have c1 : o' 1 = v 1 + w 1 - o 1 := by
    have := congrArg (fun p : ℝ² => p 1) cs; simp only [PiLp.add_apply] at this; linarith
  have e1 := (sq_eq_of_dist hz).trans (sq_eq_of_dist hv).symm
  have e2 := (sq_eq_of_dist hw).trans (sq_eq_of_dist hv).symm
  have e1' := (sq_eq_of_dist hz').trans (sq_eq_of_dist hv').symm
  rw [c0, c1] at e1'
  simp only [cr, dt, sub0, sub1] at sz sz' ⊢
  refine obtuse_real (v 0) (v 1) (w 0) (w 1) (z 0) (z 1) (z' 0) (z' 1) (o 0) (o 1) ?_ ?_ e1 e2 e1' sz sz'
  · intro h
    apply hvw
    have q0 := sq_nonneg (w 0 - v 0)
    have q1 := sq_nonneg (w 1 - v 1)
    have h0 : (w 0 - v 0) ^ 2 = 0 := by linarith
    have h1 : (w 1 - v 1) ^ 2 = 0 := by linarith
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h0
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
    exact ext2 (by linarith) (by linarith)
  · rintro ⟨h0, h1⟩
    exact hoo (ext2 (by rw [c0]; linarith) (by rw [c1]; linarith))

lemma coord_eq (f : StrongDual ℝ ℝ²) (p : ℝ²) :
    f p = f (EuclideanSpace.single 0 1) * p 0 + f (EuclideanSpace.single 1 1) * p 1 := by
  have hp : p = p 0 • EuclideanSpace.single 0 (1 : ℝ) + p 1 • EuclideanSpace.single 1 (1 : ℝ) := by
    apply ext2 <;> simp
  conv_lhs => rw [hp]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm (p 0), mul_comm (p 1)]

lemma collinear_of_cr {v w x : ℝ²} (hvw : v ≠ w) (h : cr (w - v) (x - v) = 0) :
    Collinear ℝ ({v, w, x} : Set ℝ²) := by
  rw [collinear_iff_of_mem (p₀ := v) (by simp)]
  refine ⟨w - v, ?_⟩
  simp only [cr, sub0, sub1] at h
  have A : 0 < (w 0 - v 0) ^ 2 + (w 1 - v 1) ^ 2 := by
    rcases eq_or_ne (w 0 - v 0) 0 with h0 | h0
    · have h1 : w 1 - v 1 ≠ 0 := fun h1 => hvw (ext2 (by linarith) (by linarith)).symm
      positivity
    · positivity
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · set N := (p 0 - v 0) * (w 0 - v 0) + (p 1 - v 1) * (w 1 - v 1) with hN
    set A' := (w 0 - v 0) ^ 2 + (w 1 - v 1) ^ 2 with hA'
    have key0 : (p 0 - v 0) * A' = N * (w 0 - v 0) := by
      rw [hN, hA']; linear_combination (-(w 1 - v 1)) * h
    have key1 : (p 1 - v 1) * A' = N * (w 1 - v 1) := by
      rw [hN, hA']; linear_combination (w 0 - v 0) * h
    refine ⟨N / A', ?_⟩
    apply ext2
    · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sub0]
      have : N / A' * (w 0 - v 0) = p 0 - v 0 := by
        rw [div_mul_eq_mul_div, div_eq_iff A.ne']; linarith [key0]
      linarith
    · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sub1]
      have : N / A' * (w 1 - v 1) = p 1 - v 1 := by
        rw [div_mul_eq_mul_div, div_eq_iff A.ne']; linarith [key1]
      linarith

/-- Every extreme point starts a hull edge: all other points lie strictly to its left. -/
theorem hull_edge {X : Finset ℝ²} (hX : NonTrilinear (X : Set ℝ²)) {v : ℝ²} (hv : v ∈ X)
    (ext : v ∉ convexHull ℝ ((X.erase v : Finset ℝ²) : Set ℝ²)) (ne : (X.erase v).Nonempty) :
    ∃ w ∈ X.erase v, ∀ x ∈ X, x ≠ v → x ≠ w → 0 < cr (w - v) (x - v) := by
  obtain ⟨f, u, hfu, huv⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    (Set.Finite.isClosed_convexHull ℝ (Finset.finite_toSet _)) ext
  set F0 := f (EuclideanSpace.single 0 1)
  set F1 := f (EuclideanSpace.single 1 1)
  have neg : ∀ x ∈ X.erase v, F0 * (x 0 - v 0) + F1 * (x 1 - v 1) < 0 := by
    intro x hx
    have h1 := hfu x (subset_convexHull ℝ _ (Finset.mem_coe.mpr hx))
    rw [coord_eq f x] at h1
    rw [coord_eq f v] at huv
    linarith
  let d (x : ℝ²) : ℝ := -(F0 * (x 0 - v 0) + F1 * (x 1 - v 1))
  let g (x : ℝ²) : ℝ := F0 * (x 1 - v 1) - F1 * (x 0 - v 0)
  obtain ⟨w, hw, wmax⟩ := Finset.exists_max_image (X.erase v) (fun x => g x / d x) ne
  refine ⟨w, hw, ?_⟩
  intro x hx xv xw
  have hx' : x ∈ X.erase v := mem_erase.mpr ⟨xv, hx⟩
  have dx : 0 < d x := by simp only [d]; linarith [neg x hx']
  have dw : 0 < d w := by simp only [d]; linarith [neg w hw]
  have le := wmax x hx'
  rw [div_le_div_iff₀ dx dw] at le
  have Fpos : 0 < F0 ^ 2 + F1 ^ 2 := by
    rcases eq_or_ne F0 0 with h0 | h0
    · have : F1 ≠ 0 := by
        intro h1; have := neg w hw; rw [h0, h1] at this; linarith
      positivity
    · positivity
  have iden : cr (w - v) (x - v) * (F0 ^ 2 + F1 ^ 2) = g w * d x - d w * g x := by
    simp only [cr, sub0, sub1, d, g]; ring
  have nn : 0 ≤ cr (w - v) (x - v) := by
    by_contra h; push Not at h
    have : cr (w - v) (x - v) * (F0 ^ 2 + F1 ^ 2) < 0 := mul_neg_of_neg_of_pos h Fpos
    linarith
  rcases nn.lt_or_eq with h | h
  · exact h
  · exfalso
    have wv : w ≠ v := (mem_erase.mp hw).1
    have col := collinear_of_cr (Ne.symm wv) h.symm
    exact hX (show v ∈ (X : Set ℝ²) from hv) (show w ∈ (X : Set ℝ²) from (mem_erase.mp hw).2)
      (show x ∈ (X : Set ℝ²) from hx) (Ne.symm wv) (Ne.symm xw) (Ne.symm xv) col

/-- Open sector at the origin from `a` counterclockwise to `b` (for `cr a b > 0`). -/
def inS (a b : ℝ²) (x : ℝ × ℝ) : Prop :=
  0 < a 0 * x.2 - a 1 * x.1 ∧ 0 < x.1 * b 1 - x.2 * b 0

/-- A sector with an obtuse opening contains one of the four directions `±x`, `±Jx`. -/
lemma four_dir (a b : ℝ²) (h : dt a b < 0) (x : ℝ × ℝ) (hx : 0 < x.1 ^ 2 + x.2 ^ 2) :
    inS a b x ∨ inS a b (-x.1, -x.2) ∨ inS a b (-x.2, x.1) ∨ inS a b (x.2, -x.1) := by
  simp only [dt] at h
  simp only [inS]
  have iden : (a 0 * b 0 + a 1 * b 1) * (x.1 ^ 2 + x.2 ^ 2) =
      -((a 0 * x.2 - a 1 * x.1) * (x.1 * b 1 - x.2 * b 0) +
        (a 0 * x.1 - a 1 * (-x.2)) * ((-x.2) * b 1 - x.1 * b 0)) := by ring
  have neg : (a 0 * b 0 + a 1 * b 1) * (x.1 ^ 2 + x.2 ^ 2) < 0 := mul_neg_of_neg_of_pos h hx
  have sum : 0 < (a 0 * x.2 - a 1 * x.1) * (x.1 * b 1 - x.2 * b 0) +
      (a 0 * x.1 - a 1 * (-x.2)) * ((-x.2) * b 1 - x.1 * b 0) := by linarith
  by_cases s1 : 0 < (a 0 * x.2 - a 1 * x.1) * (x.1 * b 1 - x.2 * b 0)
  · rcases pos_and_pos_or_neg_and_neg_of_mul_pos s1 with ⟨p, q⟩ | ⟨p, q⟩
    · exact Or.inl ⟨p, q⟩
    · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  · have s2 : 0 < (a 0 * x.1 - a 1 * (-x.2)) * ((-x.2) * b 1 - x.1 * b 0) := by linarith
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos s2 with ⟨p, q⟩ | ⟨p, q⟩
    · exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith⟩))

/-- An obtuse sector contains a direction `d` together with its quarter turn `Jd`. -/
lemma two_dirs (a b : ℝ²) (h1 : 0 < cr a b) (h2 : dt a b < 0) :
    ∃ d : ℝ × ℝ, 0 < d.1 ^ 2 + d.2 ^ 2 ∧ inS a b d ∧ inS a b (-d.2, d.1) := by
  simp only [cr, dt] at h1 h2
  set D := a 0 * b 1 - a 1 * b 0 with hD
  set P := a 0 * b 0 + a 1 * b 1 with hP
  have an : 0 < a 0 ^ 2 + a 1 ^ 2 := by
    rcases eq_or_ne (a 0) 0 with h | h
    · have : a 1 ≠ 0 := by intro h'; rw [hD, h, h'] at h1; simp at h1
      positivity
    · positivity
  refine ⟨(2 * D * a 0 + P * a 1, 2 * D * a 1 - P * a 0), ?_, ?_, ?_⟩
  · have : (2 * D * a 0 + P * a 1) ^ 2 + (2 * D * a 1 - P * a 0) ^ 2 =
        (4 * D ^ 2 + P ^ 2) * (a 0 ^ 2 + a 1 ^ 2) := by ring
    rw [this]; positivity
  · simp only [inS]
    constructor
    · have : a 0 * (2 * D * a 1 - P * a 0) - a 1 * (2 * D * a 0 + P * a 1) =
          -P * (a 0 ^ 2 + a 1 ^ 2) := by ring
      rw [this]; exact mul_pos (by linarith) an
    · have : (2 * D * a 0 + P * a 1) * b 1 - (2 * D * a 1 - P * a 0) * b 0 = 2 * D ^ 2 + P ^ 2 := by
        rw [hD, hP]; ring
      rw [this]; positivity
  · simp only [inS]
    constructor
    · have : a 0 * (2 * D * a 0 + P * a 1) - a 1 * (-(2 * D * a 1 - P * a 0)) =
          2 * D * (a 0 ^ 2 + a 1 ^ 2) := by ring
      rw [this]; positivity
    · have : (-(2 * D * a 1 - P * a 0)) * b 1 - (2 * D * a 0 + P * a 1) * b 0 = -P * D := by
        rw [hD, hP]; ring
      rw [this]; exact mul_pos (by linarith) h1

/-- Directions in a sector spanned by two vectors of an open half-plane stay in it. -/
lemma sector_half (a b : ℝ²) (F0 F1 : ℝ) (h : 0 < cr a b) (ha : F0 * a 0 + F1 * a 1 < 0)
    (hb : F0 * b 0 + F1 * b 1 < 0) (x : ℝ × ℝ) (hx : inS a b x) : F0 * x.1 + F1 * x.2 < 0 := by
  simp only [cr] at h
  obtain ⟨p, q⟩ := hx
  have cram : (a 0 * b 1 - a 1 * b 0) * (F0 * x.1 + F1 * x.2) =
      (x.1 * b 1 - x.2 * b 0) * (F0 * a 0 + F1 * a 1) +
        (a 0 * x.2 - a 1 * x.1) * (F0 * b 0 + F1 * b 1) := by ring
  have : (x.1 * b 1 - x.2 * b 0) * (F0 * a 0 + F1 * a 1) +
      (a 0 * x.2 - a 1 * x.1) * (F0 * b 0 + F1 * b 1) < 0 := by
    have := mul_neg_of_pos_of_neg q ha
    have := mul_neg_of_pos_of_neg p hb
    linarith
  by_contra hc; push Not at hc
  have := mul_nonneg h.le hc
  linarith

/-- Sectors of two hull edges seen from a common point `z` cannot overlap unless both edge
lines pass through all four endpoints. -/
lemma sector_disjoint {v w v' w' z : ℝ²} (x : ℝ × ℝ)
    (Lv' : 0 ≤ cr (w - v) (v' - v)) (Lw' : 0 ≤ cr (w - v) (w' - v))
    (Lv : 0 ≤ cr (w' - v') (v - v')) (Lw : 0 ≤ cr (w' - v') (w - v'))
    (h1 : inS (v - z) (w - z) x) (h2 : inS (v' - z) (w' - z) x) :
    cr (w - v) (v' - v) = 0 ∧ cr (w - v) (w' - v) = 0 := by
  simp only [inS, cr, sub0, sub1] at *
  obtain ⟨p1, q1⟩ := h1
  obtain ⟨p2, q2⟩ := h2
  set α := x.1 * (w 1 - z 1) - x.2 * (w 0 - z 0)
  set β := (v 0 - z 0) * x.2 - (v 1 - z 1) * x.1
  set α' := x.1 * (w' 1 - z 1) - x.2 * (w' 0 - z 0)
  set β' := (v' 0 - z 0) * x.2 - (v' 1 - z 1) * x.1
  have I : α' * ((w 0 - v 0) * (v' 1 - v 1) - (w 1 - v 1) * (v' 0 - v 0)) +
      β' * ((w 0 - v 0) * (w' 1 - v 1) - (w 1 - v 1) * (w' 0 - v 0)) +
      α * ((w' 0 - v' 0) * (v 1 - v' 1) - (w' 1 - v' 1) * (v 0 - v' 0)) +
      β * ((w' 0 - v' 0) * (w 1 - v' 1) - (w' 1 - v' 1) * (w 0 - v' 0)) = 0 := by
    ring
  have t1 := mul_nonneg q2.le Lv'
  have t2 := mul_nonneg p2.le Lw'
  have t3 := mul_nonneg q1.le Lv
  have t4 := mul_nonneg p1.le Lw
  have z1 : α' * ((w 0 - v 0) * (v' 1 - v 1) - (w 1 - v 1) * (v' 0 - v 0)) = 0 := by linarith
  have z2 : β' * ((w 0 - v 0) * (w' 1 - v 1) - (w 1 - v 1) * (w' 0 - v 0)) = 0 := by linarith
  exact ⟨(mul_eq_zero.mp z1).resolve_left q2.ne', (mul_eq_zero.mp z2).resolve_left p2.ne'⟩

lemma sep_coords {X : Finset ℝ²} {v : ℝ²}
    (ext : v ∉ convexHull ℝ ((X.erase v : Finset ℝ²) : Set ℝ²)) :
    ∃ F0 F1 : ℝ, ∀ y ∈ X.erase v, F0 * (y 0 - v 0) + F1 * (y 1 - v 1) < 0 := by
  obtain ⟨f, u, hfu, huv⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    (Set.Finite.isClosed_convexHull ℝ (Finset.finite_toSet _)) ext
  refine ⟨f (EuclideanSpace.single 0 1), f (EuclideanSpace.single 1 1), ?_⟩
  intro y hy
  have h1 := hfu y (subset_convexHull ℝ _ (Finset.mem_coe.mpr hy))
  rw [coord_eq f y] at h1
  rw [coord_eq f v] at huv
  linarith

lemma cr_swap (v w z : ℝ²) : cr (v - w) (z - w) = -cr (w - v) (z - v) := by
  simp only [cr, sub0, sub1]; ring

lemma cr_at (v w z : ℝ²) : cr (w - v) (z - v) = cr (v - z) (w - z) := by
  simp only [cr, sub0, sub1]; ring

open scoped Classical in
/-- A point sees at most three hull edges at an obtuse angle, and at most one if it is itself
an extreme point. -/
theorem obtuse_count {X E : Finset ℝ²} (w : ℝ² → ℝ²)
    (hw : ∀ v ∈ E, w v ∈ X ∧ w v ≠ v ∧ v ∈ X ∧
      ∀ y ∈ X, y ≠ v → y ≠ w v → 0 < cr (w v - v) (y - v))
    {z : ℝ²} (hz : z ∈ X) :
    (E.filter (fun v => z ≠ v ∧ z ≠ w v ∧ dt (v - z) (w v - z) < 0)).card ≤
      (if (∃ F0 F1 : ℝ, ∀ y ∈ X.erase z, F0 * (y 0 - z 0) + F1 * (y 1 - z 1) < 0) then 1 else 3) := by
  set V := E.filter (fun v => z ≠ v ∧ z ≠ w v ∧ dt (v - z) (w v - z) < 0) with hV
  have Dpos : ∀ v ∈ V, 0 < cr (v - z) (w v - z) := by
    intro v hv
    obtain ⟨hvE, zv, zw, -⟩ := mem_filter.mp hv
    rw [← cr_at]; exact (hw v hvE).2.2.2 z hz zv zw
  have Lnn : ∀ v ∈ E, ∀ y ∈ X, 0 ≤ cr (w v - v) (y - v) := by
    intro v hv y hy
    by_cases h1 : y = v
    · rw [h1, sub_self]; simp [cr]
    by_cases h2 : y = w v
    · rw [h2]; simp only [cr, sub0, sub1]; nlinarith
    exact ((hw v hv).2.2.2 y hy h1 h2).le
  have disj : ∀ v ∈ V, ∀ v' ∈ V, v ≠ v' → ∀ x, inS (v - z) (w v - z) x →
      ¬ inS (v' - z) (w v' - z) x := by
    intro v hv v' hv' ne x h1 h2
    have hvE := (mem_filter.mp hv).1
    have hv'E := (mem_filter.mp hv').1
    obtain ⟨wX, wv, vX, strict⟩ := hw v hvE
    obtain ⟨wX', wv', vX', strict'⟩ := hw v' hv'E
    obtain ⟨e1, e2⟩ := sector_disjoint x (Lnn v hvE v' vX') (Lnn v hvE (w v') wX')
      (Lnn v' hv'E v vX) (Lnn v' hv'E (w v) wX) h1 h2
    have a1 : v' = w v := by
      by_contra h; exact (strict v' vX' (Ne.symm ne) h).ne' e1
    have a2 : w v' = v := by
      by_contra h
      have : w v' ≠ w v := by rw [← a1]; exact wv'
      exact (strict (w v') wX' h this).ne' e2
    have zpos := Dpos v hv
    have zpos' := Dpos v' hv'
    rw [a2, a1, ← cr_at, cr_swap, cr_at] at zpos'
    linarith
  split_ifs with hext
  · obtain ⟨F0, F1, hF⟩ := hext
    by_contra hc; push Not at hc
    obtain ⟨v1, h1, v2, h2, ne12⟩ := one_lt_card.mp hc
    have hv1E := (mem_filter.mp h1).1
    have hv2E := (mem_filter.mp h2).1
    obtain ⟨-, -, obt1⟩ := (mem_filter.mp h1).2
    obtain ⟨d, dpos, dS, JdS⟩ := two_dirs (v1 - z) (w v1 - z) (Dpos v1 h1) obt1
    have half : ∀ v ∈ V, ∀ x, inS (v - z) (w v - z) x → F0 * x.1 + F1 * x.2 < 0 := by
      intro v hv x hx
      obtain ⟨hvE, zv, zw, -⟩ := mem_filter.mp hv
      obtain ⟨wX, -, vX, -⟩ := hw v hvE
      have ha := hF v (mem_erase.mpr ⟨Ne.symm zv, vX⟩)
      have hb := hF (w v) (mem_erase.mpr ⟨Ne.symm zw, wX⟩)
      exact sector_half (v - z) (w v - z) F0 F1 (Dpos v hv) (by simpa [sub0, sub1] using ha)
        (by simpa [sub0, sub1] using hb) x hx
    have fd := half v1 h1 d dS
    have fJd := half v1 h1 _ JdS
    obtain ⟨-, -, obt2⟩ := (mem_filter.mp h2).2
    rcases four_dir (v2 - z) (w v2 - z) obt2 d dpos with h | h | h | h
    · exact disj v1 h1 v2 h2 ne12 d dS h
    · have := half v2 h2 _ h; simp only at this; linarith
    · exact disj v1 h1 v2 h2 ne12 _ JdS h
    · have := half v2 h2 _ h; simp only at this; linarith
  · rcases V.eq_empty_or_nonempty with he | ⟨v1, h1⟩
    · rw [he]; simp
    obtain ⟨-, -, obt1⟩ := (mem_filter.mp h1).2
    obtain ⟨d, dpos, dS, JdS⟩ := two_dirs (v1 - z) (w v1 - z) (Dpos v1 h1) obt1
    let dir (v : ℝ²) : ℝ × ℝ :=
      if inS (v - z) (w v - z) (-d.1, -d.2) then (-d.1, -d.2) else (d.2, -d.1)
    have dirS : ∀ v ∈ V.erase v1, inS (v - z) (w v - z) (dir v) := by
      intro v hv
      obtain ⟨ne, hvV⟩ := mem_erase.mp hv
      obtain ⟨-, -, obt⟩ := (mem_filter.mp hvV).2
      simp only [dir]
      split_ifs with hh
      · exact hh
      · rcases four_dir (v - z) (w v - z) obt d dpos with h | h | h | h
        · exact absurd h (disj v1 h1 v hvV (Ne.symm ne) d dS)
        · exact absurd h hh
        · exact absurd h (disj v1 h1 v hvV (Ne.symm ne) _ JdS)
        · exact h
    have le2 : (V.erase v1).card ≤ 2 := by
      have sub : (V.erase v1).image dir ⊆ {(-d.1, -d.2), (d.2, -d.1)} := by
        intro x hx
        obtain ⟨v, -, rfl⟩ := mem_image.mp hx
        simp only [dir]
        split_ifs <;> simp
      have inj : Set.InjOn dir (V.erase v1 : Set ℝ²) := by
        intro v hv v' hv' e
        by_contra ne
        have h1' := dirS v hv
        have h2' := dirS v' hv'
        rw [e] at h1'
        exact disj v (mem_of_mem_erase hv) v' (mem_of_mem_erase hv') ne _ h1' h2'
      rw [← card_image_of_injOn inj]
      exact (card_le_card sub).trans (card_le_two)
    have := card_erase_add_one h1
    omega

lemma decomp {X e T : Finset ℝ²} (he : e.card = 2) (hT : T ∈ X.powersetCard 3) (heT : e ⊆ T) :
    ∃ z ∈ X, z ∉ e ∧ T = insert z e := by
  obtain ⟨TX, T3⟩ := mem_powersetCard.mp hT
  have c1 : (T \ e).card = 1 := by rw [card_sdiff_of_subset heT, T3, he]
  obtain ⟨z, hz⟩ := card_eq_one.mp c1
  have zT : z ∈ T \ e := by rw [hz]; exact mem_singleton_self z
  refine ⟨z, TX (mem_sdiff.mp zT).1, (mem_sdiff.mp zT).2, ?_⟩
  rw [← singleton_union, ← hz, sdiff_union_of_subset heT]

open scoped Classical in
/-- On a hull edge, the ordered equal-radius pairs of triangles number at most twice the
obtuse completions. -/
theorem ord_le {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²)) {v w : ℝ²}
    (vX : v ∈ X) (wX : w ∈ X) (vw : v ≠ w)
    (strict : ∀ y ∈ X, y ≠ v → y ≠ w → 0 < cr (w - v) (y - v)) :
    ((((X.powersetCard 3).filter (({v, w} : Finset ℝ²) ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (({v, w} : Finset ℝ²) ⊆ ·))).filter
        (fun x => x.2 ≠ x.1 ∧ ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card ≤
      2 * (X.filter (fun z => z ≠ v ∧ z ≠ w ∧ dt (v - z) (w - z) < 0)).card := by
  obtain ⟨c, track, cap⟩ := Erdos827RefinedGeo.radius_coloring X gp
  set e : Finset ℝ² := {v, w} with he
  have e2 : e.card = 2 := card_pair vw
  have eX : e ⊆ X := by
    intro x hx; rcases mem_insert.mp hx with rfl | hx
    · exact vX
    · rw [mem_singleton.mp hx]; exact wX
  set S := (X.powersetCard 3).filter (e ⊆ ·) with hS
  set P := (S ×ˢ S).filter
    (fun x => x.2 ≠ x.1 ∧ ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r) with hP
  let obt (T : Finset ℝ²) : Prop := ∀ z ∈ T, z ≠ v → z ≠ w → dt (v - z) (w - z) < 0
  set O := S.filter obt with hO
  have col : ∀ x ∈ P, c x.1 = c x.2 := by
    intro x hx
    obtain ⟨hx, -, r, h1, h2⟩ := mem_filter.mp hx
    obtain ⟨s1, s2⟩ := mem_product.mp hx
    obtain ⟨t1, t1c⟩ := mem_powersetCard.mp (mem_filter.mp s1).1
    obtain ⟨t2, t2c⟩ := mem_powersetCard.mp (mem_filter.mp s2).1
    exact ((track _ t1 t1c r).mpr h1).trans ((track _ t2 t2c r).mpr h2).symm
  have uniq : ∀ T ∈ S, ∀ U ∈ S, ∀ U2 ∈ S, U ≠ T → U2 ≠ T → c U = c T → c U2 = c T →
      U = U2 := by
    intro T hT U hU U2 hU2 ne1 ne2 c1 c2
    by_contra ne3
    have fib := OMA.DenseMany.edge_fiber X e c (c T) e2 (cap e eX e2 (c T))
    have sub : ({T, U, U2} : Finset (Finset ℝ²)) ⊆
        ((X.powersetCard 3).filter (e ⊆ ·)).filter (fun T3 => c T3 = c T) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_filter.mpr ⟨hT, rfl⟩
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_filter.mpr ⟨hU, c1⟩
      · rw [mem_singleton.mp hx]; exact mem_filter.mpr ⟨hU2, c2⟩
    have c3 : ({T, U, U2} : Finset (Finset ℝ²)).card = 3 :=
      card_eq_three.mpr ⟨_, _, _, Ne.symm ne1, Ne.symm ne2, ne3, rfl⟩
    have := card_le_card sub
    omega
  have geo : ∀ x ∈ P, ¬ obt x.1 → obt x.2 := by
    intro x hx nob
    obtain ⟨hxx, ne, r, h1, h2⟩ := mem_filter.mp hx
    obtain ⟨s1, s2⟩ := mem_product.mp hxx
    obtain ⟨z, zX, ze, hT⟩ := decomp e2 (mem_filter.mp s1).1 (mem_filter.mp s1).2
    obtain ⟨y2, zX2, ze2, hU⟩ := decomp e2 (mem_filter.mp s2).1 (mem_filter.mp s2).2
    have zv : z ≠ v := fun h => ze (by rw [h]; simp [he])
    have zw : z ≠ w := fun h => ze (by rw [h]; simp [he])
    have zv2 : y2 ≠ v := fun h => ze2 (by rw [h]; simp [he])
    have zw2 : y2 ≠ w := fun h => ze2 (by rw [h]; simp [he])
    have zz : z ≠ y2 := by intro h; apply ne; rw [hT, hU, h]
    have nobz : ¬ dt (v - z) (w - z) < 0 := by
      intro hlt; apply nob
      intro y hy yv yw
      rw [hT] at hy
      rcases mem_insert.mp hy with rfl | hy
      · exact hlt
      · exfalso; rcases mem_insert.mp hy with rfl | hy
        · exact yv rfl
        · exact yw (mem_singleton.mp hy)
    intro y hy yv yw
    have yz : y = y2 := by
      rw [hU] at hy
      rcases mem_insert.mp hy with rfl | hy
      · rfl
      · exfalso; rcases mem_insert.mp hy with rfl | hy
        · exact yv rfl
        · exact yw (mem_singleton.mp hy)
    rw [yz]
    obtain ⟨o, ho⟩ := h1
    obtain ⟨o2, ho2⟩ := h2
    have mT : ∀ p, p = v ∨ p = w ∨ p = z → p ∈ x.1 := by
      intro p hp; rw [hT]; rcases hp with rfl | rfl | rfl <;> simp [he]
    have mU : ∀ p, p = v ∨ p = w ∨ p = y2 → p ∈ x.2 := by
      intro p hp; rw [hU]; rcases hp with rfl | rfl | rfl <;> simp [he]
    have hoo : o ≠ o2 := by
      intro hoo
      apply gp.2 (↑({v, w, z, y2} : Finset ℝ²))
      · intro p hp
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact vX
        · exact wX
        · exact zX
        · exact zX2
      · rw [Set.ncard_coe_finset]
        rw [card_insert_of_notMem (by simp [vw, Ne.symm zv, Ne.symm zv2]),
          card_insert_of_notMem (by simp [Ne.symm zw, Ne.symm zw2]),
          card_insert_of_notMem (by simp [zz]), card_singleton]
      · refine ⟨o, r, ?_⟩
        intro p hp
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact ho _ (mT _ (Or.inl rfl))
        · exact ho _ (mT _ (Or.inr (Or.inl rfl)))
        · exact ho _ (mT _ (Or.inr (Or.inr rfl)))
        · rw [hoo]; exact ho2 _ (mU _ (Or.inr (Or.inr rfl)))
    rcases one_obtuse vw hoo (ho z (mT _ (Or.inr (Or.inr rfl)))) (ho v (mT _ (Or.inl rfl)))
        (ho w (mT _ (Or.inr (Or.inl rfl)))) (ho2 y2 (mU _ (Or.inr (Or.inr rfl))))
        (ho2 v (mU _ (Or.inl rfl))) (ho2 w (mU _ (Or.inr (Or.inl rfl))))
        (strict z zX zv zw) (strict y2 zX2 zv2 zw2) with h | h
    · exact absurd h nobz
    · exact h
  have split := card_filter_add_card_filter_not (s := P) (fun x => obt x.1)
  have A : (P.filter (fun x => obt x.1)).card ≤ O.card := by
    apply card_le_card_of_injOn (fun x => x.1)
    · intro x hx
      obtain ⟨hxP, ob⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp hxP).1).1, ob⟩
    · intro x hx y hy exy
      obtain ⟨hxP, -⟩ := mem_filter.mp hx
      obtain ⟨hyP, -⟩ := mem_filter.mp hy
      have hx2 := (mem_product.mp (mem_filter.mp hxP).1)
      have hy2 := (mem_product.mp (mem_filter.mp hyP).1)
      simp only at exy
      have cx := col x hxP
      have cy := col y hyP
      have e2' : x.2 = y.2 := by
        apply uniq x.1 hx2.1 x.2 hx2.2 y.2 hy2.2 (mem_filter.mp hxP).2.1
          (by rw [exy]; exact (mem_filter.mp hyP).2.1) cx.symm (by rw [exy]; exact cy.symm)
      exact Prod.ext exy e2'
  have B : (P.filter (fun x => ¬ obt x.1)).card ≤ O.card := by
    apply card_le_card_of_injOn (fun x => x.2)
    · intro x hx
      obtain ⟨hxP, nob⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp hxP).1).2, geo x hxP nob⟩
    · intro x hx y hy exy
      obtain ⟨hxP, -⟩ := mem_filter.mp hx
      obtain ⟨hyP, -⟩ := mem_filter.mp hy
      have hx2 := (mem_product.mp (mem_filter.mp hxP).1)
      have hy2 := (mem_product.mp (mem_filter.mp hyP).1)
      simp only at exy
      have cx := col x hxP
      have cy := col y hyP
      have e1' : x.1 = y.1 := by
        apply uniq x.2 hx2.2 x.1 hx2.1 y.1 hy2.1 (Ne.symm (mem_filter.mp hxP).2.1)
          (by rw [exy]; exact Ne.symm (mem_filter.mp hyP).2.1) cx (by rw [exy]; exact cy)
      exact Prod.ext e1' exy
  have C : O.card ≤ (X.filter (fun z => z ≠ v ∧ z ≠ w ∧ dt (v - z) (w - z) < 0)).card := by
    have sub : O ⊆ (X.filter (fun z => z ≠ v ∧ z ≠ w ∧ dt (v - z) (w - z) < 0)).image
        (fun z => insert z e) := by
      intro T hT
      obtain ⟨hTS, ob⟩ := mem_filter.mp hT
      obtain ⟨z, zX, ze, hTz⟩ := decomp e2 (mem_filter.mp hTS).1 (mem_filter.mp hTS).2
      have zv : z ≠ v := fun h => ze (by rw [h]; simp [he])
      have zw : z ≠ w := fun h => ze (by rw [h]; simp [he])
      exact mem_image.mpr ⟨z, mem_filter.mpr ⟨zX, zv, zw,
        ob z (by rw [hTz]; exact mem_insert_self z e) zv zw⟩, hTz.symm⟩
    exact (card_le_card sub).trans card_image_le
  omega


open scoped Classical in
/-- The hull lemma: a hull with `k` vertices forces twice the pair deficit to be at least
`38 k - 222`. -/
theorem hull_bound (X : Finset ℝ²) (size : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²)) :
    38 * (X.filter (fun x => x ∉ convexHull ℝ ((X.erase x : Finset ℝ²) : Set ℝ²))).card ≤
    222 + ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
        ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card) := by
  set E := X.filter (fun x => x ∉ convexHull ℝ ((X.erase x : Finset ℝ²) : Set ℝ²)) with hE
  have hvE : ∀ v ∈ E, v ∈ X ∧ v ∉ convexHull ℝ ((X.erase v : Finset ℝ²) : Set ℝ²) :=
    fun v hv => mem_filter.mp hv
  have ne : ∀ v ∈ X, (X.erase v).Nonempty := by
    intro v hv
    apply card_pos.mp
    rw [card_erase_of_mem hv, size]; norm_num
  have exw : ∀ v ∈ E, ∃ w ∈ X.erase v, ∀ x ∈ X, x ≠ v → x ≠ w → 0 < cr (w - v) (x - v) :=
    fun v hv => hull_edge gp.1 (hvE v hv).1 (hvE v hv).2 (ne v (hvE v hv).1)
  choose! w hw hstrict using exw
  have hw' : ∀ v ∈ E, w v ∈ X ∧ w v ≠ v ∧ v ∈ X ∧
      ∀ y ∈ X, y ≠ v → y ≠ w v → 0 < cr (w v - v) (y - v) :=
    fun v hv => ⟨(mem_erase.mp (hw v hv)).2, (mem_erase.mp (hw v hv)).1, (hvE v hv).1,
      hstrict v hv⟩
  -- the edges are distinct pairs
  have inj : ∀ v ∈ E, ∀ v' ∈ E, ({v, w v} : Finset ℝ²) = {v', w v'} → v = v' := by
    intro v hv v' hv' h
    by_contra nev
    obtain ⟨wX, wv, vX, st⟩ := hw' v hv
    obtain ⟨wX', wv', vX', st'⟩ := hw' v' hv'
    have a1 : v' = w v := by
      have : v' ∈ ({v, w v} : Finset ℝ²) := by rw [h]; simp
      rcases mem_insert.mp this with h1 | h1
      · exact absurd h1.symm nev
      · exact mem_singleton.mp h1
    have a2 : w v' = v := by
      have : w v' ∈ ({v, w v} : Finset ℝ²) := by rw [h]; simp
      rcases mem_insert.mp this with h1 | h1
      · exact h1
      · exact absurd ((mem_singleton.mp h1).trans a1.symm) wv'
    obtain ⟨y, hy⟩ : ((X.erase v).erase (w v)).Nonempty := by
      apply card_pos.mp
      rw [card_erase_of_mem (mem_erase.mpr ⟨wv, wX⟩), card_erase_of_mem vX, size]; norm_num
    obtain ⟨yw, hy⟩ := mem_erase.mp hy
    obtain ⟨yv, yX⟩ := mem_erase.mp hy
    have p1 := st y yX yv yw
    have p2 := st' y yX (by rw [a1]; exact yw) (by rw [a2]; exact yv)
    rw [a2, a1, cr_swap] at p2
    linarith
  -- each hull edge loses at least 34 - 2 in(e)
  have step2 : ∀ v ∈ E, ((((X.powersetCard 3).filter (({v, w v} : Finset ℝ²) ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (({v, w v} : Finset ℝ²) ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
        ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card ≤
      2 * (X.filter (fun z => z ≠ v ∧ z ≠ w v ∧ dt (v - z) (w v - z) < 0)).card := by
    intro v hv
    obtain ⟨wX, wv, vX, st⟩ := hw' v hv
    exact ord_le gp vX wX (Ne.symm wv) st
  have step1 : ∑ v ∈ E, (34 - ((((X.powersetCard 3).filter (({v, w v} : Finset ℝ²) ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (({v, w v} : Finset ℝ²) ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
        ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card) ≤
      ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
        ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
          ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card) := by
    have himg := sum_image (s := E) (g := fun v => ({v, w v} : Finset ℝ²))
      (f := fun B => (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
        ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
          ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card))
      (fun v hv v2 hv2 h => inj v hv v2 hv2 h)
    refine le_trans (le_of_eq himg.symm) ?_
    apply sum_le_sum_of_subset
    intro B hB
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hB
    obtain ⟨wX, wv, vX, -⟩ := hw' v hv
    refine mem_powersetCard.mpr ⟨?_, card_pair (Ne.symm wv)⟩
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact vX
    · rw [mem_singleton.mp hx]; exact wX
  -- counting obtuse incidences
  have step3 : ∑ v ∈ E, (X.filter (fun z => z ≠ v ∧ z ≠ w v ∧ dt (v - z) (w v - z) < 0)).card =
      ∑ z ∈ X, (E.filter (fun v => z ≠ v ∧ z ≠ w v ∧ dt (v - z) (w v - z) < 0)).card :=
    OMA.DenseMany.exchange E X (fun v z => z ≠ v ∧ z ≠ w v ∧ dt (v - z) (w v - z) < 0)
  have step4 : ∀ z ∈ X, (E.filter (fun v => z ≠ v ∧ z ≠ w v ∧ dt (v - z) (w v - z) < 0)).card +
      2 * (if z ∈ E then 1 else 0) ≤ 3 := by
    intro z hz
    have oc := obtuse_count w hw' hz
    by_cases hzE : z ∈ E
    · rw [if_pos hzE]
      rw [if_pos (sep_coords (hvE z hzE).2)] at oc
      omega
    · rw [if_neg hzE]
      split_ifs at oc <;> omega
  have s4 := sum_le_sum step4
  rw [sum_add_distrib, ← mul_sum, sum_const, size, smul_eq_mul, ← card_filter] at s4
  have hEX : X.filter (fun z => z ∈ E) = E := by
    ext z; simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨(hvE z h).1, h⟩⟩
  rw [hEX] at s4
  have per : ∀ v ∈ E, 34 ≤ (34 - ((((X.powersetCard 3).filter (({v, w v} : Finset ℝ²) ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (({v, w v} : Finset ℝ²) ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
        ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card) +
      2 * (X.filter (fun z => z ≠ v ∧ z ≠ w v ∧ dt (v - z) (w v - z) < 0)).card := by
    intro v hv
    have := step2 v hv
    omega
  have sper := sum_le_sum per
  rw [sum_const, smul_eq_mul, sum_add_distrib, ← mul_sum, step3] at sper
  omega

end OMA.HullLemma

open scoped Classical in
theorem OMA.Leaf_R1_H3_R3_H1_R1_H1 : OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1.H1 :=
  fun X size gp => OMA.HullLemma.hull_bound X size gp


-- ===== reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.lean =====

-- Reduction Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1 of step Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2
-- Credit: @mht77
-- Reused code: the statement of the second hypothesis of n_five_le.R1.H3.R3.H1.R1 by @bnb9001,
-- which itself reuses the refined count of n_five_le.R1.H3.R3 and, through it, @ivillar,
-- @Genbox, Marcus Buffett and @lettucrisp.

/- # Erdős 827, a vertex with two dense radii: two more linear inequalities

Notation for 37 points in general position. For a vertex `a` and a radius `r`, the fan is the
graph on the other 36 points whose edges are the pairs `{b, c}` with circumradius of `a b c`
equal to `r`; it has `e` edges, maximum degree two, and `t` points of degree two.

* `E1 = Σ e (e - 1)` over all fans: the number of ordered pairs of distinct triangles with a
  common vertex and a common circumradius. In the statements it is the double sum of
  `(class size) - 1` over the 630 triangles at each vertex.
* `D`: the number of four-sets with two faces of equal circumradius.
* `Def'`: the doubled pair deficit of `n_five_le.R1.H3.R3.H1.R1`, `Σ_B (34 - 2 p_B)`.

The first hypothesis is a second count of the five-sets that are not rainbow, through the common
vertex or the common edge of an equal pair (link budget) instead of the refined vertex count:
with no rainbow five-set, `778554 ≤ 46 D + E1`. It is a different inequality from
`EX ≥ 23310 + 21 Def'` already in the statement: that one weighs the classes above twelve
against the pair deficit, this one weighs all classes against the four-sets.

The second hypothesis holds for every configuration. In one fan, `2 e ≤ 36 + t` because the
degrees are at most two, hence `e (e - 1) ≤ 17 e + 18 t` (for `e ≤ 18` trivially, and for
`18 ≤ e ≤ 36` from `e (e - 18) ≤ 36 (e - 18) ≤ 18 t`). The points of degree two of all fans
are counted by the ordered equal pairs on a common edge, `22644 - Def'`, so
`E1 + 18 Def' ≤ 17 * 23310 + 18 * 22644 = 803862`. A fan without points of degree two (a
matching) never exceeds the baseline `17 e`.

The third hypothesis is the step itself with both inequalities added. Together with
`2 D ≤ 22644 - Def'` they give `Def' ≤ 13320` there. -/

namespace OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1
open Finset EuclideanGeometry Erdos827
open scoped Classical

/-- Weighted link count: either five points with distinct circumradii exist, or
`778554 ≤ 46 D + E1`, where `D` is the number of four-sets without distinct circumradii and
`E1` adds, for each vertex `a` and each triangle `T` at `a`, the number of other triangles at
`a` with the circumradius of `T`. -/
def H1 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  (∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y) ∨
  778554 ≤ 46 * ((X.powersetCard 4).filter (fun Q => ¬ HasDistinctCircumradii Q)).card +
    ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
      (((X.powersetCard 3).filter (fun U => a ∈ U ∧
        ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 1)

/-- Fan bound: `E1 + 18 * (doubled pair deficit) ≤ 803862` for every 37 points in general
position. The summand for a pair `B` is `34` minus the number of ordered pairs of distinct
triangles through `B` with a common circumradius. -/
def H2 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  (∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
    (((X.powersetCard 3).filter (fun U => a ∈ U ∧
      ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 1)) +
  18 * (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
      ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) ≤ 803862

/-- The configurations of `n_five_le.R1.H3.R3.H1.R1` (second hypothesis: a vertex with two
distinct dense radii, the counting inequality and the hull bound), with the weighted link
inequality `778554 ≤ 46 D + E1` and the fan bound `E1 + 18 Def' ≤ 803862` added. -/
def H3 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  23310 + 21 * (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
      ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) ≤
    ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
      (((X.powersetCard 3).filter (fun U => a ∈ U ∧
        ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12) →
  38 * (X.filter (fun x => x ∉ convexHull ℝ ((X.erase x : Finset ℝ²) : Set ℝ²))).card ≤
    222 + ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
        ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card) →
  778554 ≤ 46 * ((X.powersetCard 4).filter (fun Q => ¬ HasDistinctCircumradii Q)).card +
    ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
      (((X.powersetCard 3).filter (fun U => a ∈ U ∧
        ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 1) →
  (∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
    (((X.powersetCard 3).filter (fun U => a ∈ U ∧
      ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 1)) +
  18 * (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
      ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) ≤ 803862 →
  (∃ a ∈ X, ∃ r s : ℝ, r ≠ s ∧
    13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) r)).card ∧
    13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) s)).card) →
  ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

theorem main : H1 → H2 → H3 → OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1.H2 := by
  intro weighted fan core X size gp count hull two
  rcases weighted X size gp with found | energy
  · exact found
  · exact core X size gp count hull energy (fan X size gp) two

end OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1


-- ===== proofs/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.H1.lean =====

-- Step Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.H1: hypothesis H1 of reduction
-- Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1
-- Credit: @mht77
--
-- REUSE. The radius colouring (Erdos827RefinedGeo.radius_coloring, after @ivillar and @Genbox)
-- and OMA.DenseMany.exchange / shadow_budget (after Marcus Buffett and @lettucrisp) come from
-- the imported reduction n_five_le.R1.H3.R3. link_budget_sum is the link budget of that
-- reduction with the class size in place of a uniform cap.

/- # Erdős 827: the weighted link count

Let `D` be the four-sets with two faces of equal colour and `E` the five-sets that contain none
of them. If no five-set is rainbow, every member of `D ∪ E` is the union of two equal-coloured
triangles meeting in two points (for `D`) or one point (for `E`). Counting these pairs at the
vertices of the intersection gives `2 (2 |D| + |E|) ≤ E1`, where `E1` is the number of ordered
pairs of distinct equal-coloured triangles with a common vertex. The shadow bound
`|E| ≥ 435897 - 25 |D| - 46620` then gives `778554 ≤ 46 |D| + E1`. -/

namespace OMA.WeightedLink827
open Finset OMA.DenseMany
open scoped Classical
variable {α : Type*} [DecidableEq α]

lemma link_budget_sum (S : Finset (Finset α)) (c : Finset α → ℝ) (F : Finset (Finset α))
    (p q : Finset α → Finset α)
    (pair : ∀ Y∈F, p Y∈S ∧ q Y∈S ∧ p Y ≠ q Y ∧ c (p Y)=c (q Y) ∧ p Y ∪ q Y=Y) :
    2*F.card ≤ ∑ T ∈ S, ((S.filter fun U => c U = c T).card - 1) := by
  classical
  let R (Y T : Finset α) := T=p Y ∨ T=q Y
  have low (Y) (h : Y∈F) : 2 ≤ (S.filter (R Y)).card := by
    obtain ⟨hp,hq,ne,_,_⟩ := pair Y h
    have eq : S.filter (R Y)={p Y,q Y} := by ext T; simp [R]; aesop
    simp [eq,ne]
  have high (T) (hT : T ∈ S) : (F.filter (fun Y => R Y T)).card ≤
      (S.filter fun U => c U = c T).card - 1 := by
    let other (Y : Finset α) := if T=p Y then q Y else p Y
    have info {Y} (h : Y ∈ F.filter (fun Y => R Y T)) :
        other Y ∈ S ∧ other Y ≠ T ∧ c (other Y) = c T ∧ T ∪ other Y=Y := by
      obtain ⟨hY,rel⟩ := mem_filter.mp h
      obtain ⟨hp,hq,ne,col,un⟩ := pair Y hY
      rcases rel with e|e
      · simp only [other,e,ite_true]
        exact ⟨hq,ne.symm,col.symm,un⟩
      · simp only [other,e,if_neg ne.symm]
        exact ⟨hp,ne,col,(union_comm _ _).trans un⟩
    have cmp : (F.filter (fun Y => R Y T)).card ≤ ((S.filter fun U => c U=c T).erase T).card := by
      apply card_le_card_of_injOn other
      · intro Y h
        obtain ⟨hs,hn,hc,_⟩ := info h
        exact mem_erase.mpr ⟨hn,mem_filter.mpr ⟨hs,hc⟩⟩
      · intro Y hY Z hZ eq
        rw [←(info hY).2.2.2,←(info hZ).2.2.2,eq]
    have del := card_erase_add_one (mem_filter.mpr ⟨hT,rfl⟩ : T∈S.filter fun U => c U=c T)
    omega
  calc 2*F.card = ∑ _Y ∈ F, 2 := by simp [mul_comm]
    _ ≤ ∑ Y ∈ F, (S.filter (R Y)).card := sum_le_sum low
    _ = ∑ T ∈ S, (F.filter fun Y => R Y T).card := exchange F S R
    _ ≤ _ := sum_le_sum high


theorem rainbow_five_weighted (X : Finset α) (c : Finset α → ℝ) (hX : X.card=37)
    (energy : 46 * ((X.powersetCard 4).filter
        fun Y => ¬ Set.InjOn c (Y.powersetCard 3 : Set (Finset α))).card
      + ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter ({a} ⊆ ·),
          ((((X.powersetCard 3).filter ({a} ⊆ ·)).filter fun U => c U = c T).card - 1)
      < 778554) :
    ∃ Y⊆X, Y.card=5 ∧ Set.InjOn c (Y.powersetCard 3 : Set (Finset α)) := by
  classical
  by_contra! no
  let bad (Y : Finset α) := ¬ Set.InjOn c (Y.powersetCard 3 : Set (Finset α))
  let D := (X.powersetCard 4).filter bad
  let E := (X.powersetCard 5).filter fun Y => ¬ ∃ d∈D,d⊆Y
  let F := D∪E
  have fd : D ⊆ F := subset_union_left
  have fe : E ⊆ F := subset_union_right
  have dX : D ⊆ X.powersetCard 4 := filter_subset _ _
  have eX : E ⊆ X.powersetCard 5 := filter_subset _ _
  have points {Y : Finset α} (hY : Y ∈ F) : Y⊆X := by
    rcases mem_union.mp hY with h|h
    · exact (mem_powersetCard.mp (dX h)).1
    · exact (mem_powersetCard.mp (eX h)).1
  have de : Disjoint D E := disjoint_left.mpr fun Y hd he => by
    have four := (mem_powersetCard.mp (dX hd)).2
    have five := (mem_powersetCard.mp (eX he)).2
    omega
  have pick (Y : Finset α) (hY : Y∈F) :
      ∃ p q : Finset α, p ∈ X.powersetCard 3 ∧ q ∈ X.powersetCard 3 ∧
        p≠q ∧ c p=c q ∧ p∪q=Y := by
    have hb : bad Y := by
      rcases mem_union.mp hY with h|h
      · exact (mem_filter.mp h).2
      · exact no Y (points hY) (mem_powersetCard.mp (eX h)).2
    change ¬ Set.InjOn _ _ at hb
    simp only [Set.InjOn,not_forall] at hb
    push Not at hb
    obtain ⟨p,hp,q,hq,col,ne⟩ := hb
    obtain ⟨py,sp⟩ := mem_powersetCard.mp hp
    obtain ⟨qy,sq⟩ := mem_powersetCard.mp hq
    have un : p∪q ⊆ Y := union_subset py qy
    have more : 3 < (p∪q).card := by
      by_contra! le
      have ep := eq_of_subset_of_card_le (subset_union_left (s₂ := q)) (show (p∪q).card ≤ p.card by omega)
      have eq := eq_of_subset_of_card_le (subset_union_right (s₁ := p)) (show (p∪q).card ≤ q.card by omega)
      exact ne (ep.trans eq.symm)
    refine ⟨p,q,mem_powersetCard.mpr ⟨py.trans (points hY),sp⟩,
      mem_powersetCard.mpr ⟨qy.trans (points hY),sq⟩,ne,col,?_⟩
    apply eq_of_subset_of_card_le un
    rcases mem_union.mp hY with hd|he
    · rw [(mem_powersetCard.mp (dX hd)).2]; omega
    · have sz := (mem_powersetCard.mp (eX he)).2
      by_contra! lt
      have su : (p∪q).card=4 := by omega
      apply (mem_filter.mp he).2
      refine ⟨p∪q,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨un.trans (points hY),su⟩,?_⟩,un⟩
      intro injective
      exact ne (injective (mem_powersetCard.mpr ⟨subset_union_left,sp⟩)
        (mem_powersetCard.mpr ⟨subset_union_right,sq⟩) col)
  choose! p q pair using pick
  let I (Y : Finset α) := p Y ∩ q Y
  have iX (Y) (hy : Y∈F) : I Y ⊆ X :=
    inter_subset_left.trans (mem_powersetCard.mp (pair Y hy).1).1
  have ic (Y) (hy : Y∈F) : Y.card+(I Y).card=6 := by
    obtain ⟨hp,hq,_,_,un⟩ := pair Y hy
    simpa only [I,un,(mem_powersetCard.mp hp).2,(mem_powersetCard.mp hq).2] using card_union_add_card_inter (p Y) (q Y)
  let S (B : Finset α) := (X.powersetCard 3).filter (B⊆·)
  let L (B : Finset α) := F.filter fun Y => B⊆I Y
  have degree (a : α) (_ : a∈X) : 2*((L {a}).card) ≤
      ∑ T ∈ S {a}, (((S {a}).filter fun U => c U = c T).card - 1) := by
    apply link_budget_sum (S {a}) c (L {a}) p q
    intro Y hy
    obtain ⟨yf,bi⟩ := mem_filter.mp hy
    obtain ⟨hp,hq,ne,col,un⟩ := pair Y yf
    exact ⟨mem_filter.mpr ⟨hp,bi.trans inter_subset_left⟩,mem_filter.mpr ⟨hq,bi.trans inter_subset_right⟩,ne,col,un⟩
  have countV : (∑ a ∈ X, (L {a}).card)=2*D.card+E.card := by
    change (∑ a ∈ X, (F.filter (fun Y => {a}⊆I Y)).card)=_
    rw [exchange X F (fun a Y => {a}⊆I Y)]
    have each (Y) (hy : Y∈F) : (X.filter fun a => {a}⊆I Y).card = (I Y).card := by
      congr 1; ext a
      simp only [mem_filter,singleton_subset_iff]
      exact ⟨And.right,fun ha => ⟨iX Y hy ha,ha⟩⟩
    rw [sum_congr rfl each]
    change (∑ Y ∈ D∪E, (I Y).card)=_
    rw [sum_union de]
    have dcount (Y) (hy : Y∈D) : (I Y).card=2 := by
      have := ic Y (fd hy); have := (mem_powersetCard.mp (dX hy)).2; omega
    have ecount (Y) (hy : Y∈E) : (I Y).card=1 := by
      have := ic Y (fe hy); have := (mem_powersetCard.mp (eX hy)).2; omega
    rw [sum_congr rfl dcount,sum_congr rfl ecount]
    simp [mul_comm]
  have many := sum_le_sum degree
  rw [←mul_sum,countV] at many
  change 46 * D.card + ∑ a ∈ X, ∑ T ∈ S {a}, (((S {a}).filter fun U => c U = c T).card - 1)
    < 778554 at energy
  have shadow := shadow_budget X D hX dX
  have parts := card_filter_add_card_filter_not (s := X.powersetCard 5) (fun Y => ∃ d∈D,d⊆Y)
  change _ + E.card = _ at parts
  rw [card_powersetCard,hX] at parts
  rw [show Nat.choose 37 5 = 435897 by decide] at parts
  omega

end OMA.WeightedLink827

open Finset EuclideanGeometry Erdos827 in
open scoped Classical in
theorem OMA.Leaf_R1_H3_R3_H1_R1_H2_R1_H1 : OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1.H1 := by
  intro X size gp
  obtain ⟨c, track, -⟩ := Erdos827RefinedGeo.radius_coloring X gp
  have same : ∀ T ∈ X.powersetCard 3, ∀ U ∈ X.powersetCard 3,
      ((∃ s, OnCircleOfRadius T s ∧ OnCircleOfRadius U s) ↔ c U = c T) := by
    intro T hT U hU
    obtain ⟨tx, t3⟩ := mem_powersetCard.mp hT
    obtain ⟨ux, u3⟩ := mem_powersetCard.mp hU
    constructor
    · rintro ⟨s, hs, hs'⟩
      exact ((track U ux u3 s).mpr hs').trans ((track T tx t3 s).mpr hs).symm
    · intro e
      exact ⟨c T, (track T tx t3 (c T)).mp rfl, (track U ux u3 (c T)).mp e⟩
  have rainbow_iff : ∀ Q ⊆ X, (HasDistinctCircumradii Q ↔
      Set.InjOn c (Q.powersetCard 3 : Set (Finset ℝ²))) := by
    intro Q qx
    constructor
    · intro hd T hT U hU e
      obtain ⟨tq, t3⟩ := mem_powersetCard.mp (mem_coe.mp hT)
      obtain ⟨uq, u3⟩ := mem_powersetCard.mp (mem_coe.mp hU)
      by_contra ne
      exact hd T tq U uq t3 u3 ne (c T) ((track T (tq.trans qx) t3 (c T)).mp rfl)
        ((track U (uq.trans qx) u3 (c T)).mp e.symm)
    · intro inj T tq U uq t3 u3 ne s hr hs
      apply ne
      exact inj (mem_powersetCard.mpr ⟨tq, t3⟩) (mem_powersetCard.mpr ⟨uq, u3⟩)
        (((track T (tq.trans qx) t3 s).mpr hr).trans ((track U (uq.trans qx) u3 s).mpr hs).symm)
  have dd : ((X.powersetCard 4).filter (fun Q => ¬ HasDistinctCircumradii Q)) =
      (X.powersetCard 4).filter
        (fun Y => ¬ Set.InjOn c (Y.powersetCard 3 : Set (Finset ℝ²))) := by
    apply filter_congr
    intro Q hQ
    rw [not_iff_not]
    exact rainbow_iff Q (mem_powersetCard.mp hQ).1
  have e1 : (∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
      (((X.powersetCard 3).filter (fun U => a ∈ U ∧
        ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 1)) =
      ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter ({a} ⊆ ·),
        ((((X.powersetCard 3).filter ({a} ⊆ ·)).filter fun U => c U = c T).card - 1) := by
    apply sum_congr rfl
    intro b _
    have conv : (X.powersetCard 3).filter (b ∈ ·) = (X.powersetCard 3).filter ({b} ⊆ ·) :=
      filter_congr (fun T _ => singleton_subset_iff.symm)
    rw [← conv]
    apply sum_congr rfl
    intro T hT
    obtain ⟨hT3, -⟩ := mem_filter.mp hT
    congr 2
    ext U
    simp only [mem_filter]
    constructor
    · rintro ⟨hU, bU, h⟩
      exact ⟨⟨hU, bU⟩, (same T hT3 U hU).mp h⟩
    · rintro ⟨⟨hU, bU⟩, h⟩
      exact ⟨hU, bU, (same T hT3 U hU).mpr h⟩
  by_cases energy : 46 * ((X.powersetCard 4).filter
        fun Y => ¬ Set.InjOn c (Y.powersetCard 3 : Set (Finset ℝ²))).card
      + ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter ({a} ⊆ ·),
          ((((X.powersetCard 3).filter ({a} ⊆ ·)).filter fun U => c U = c T).card - 1)
      < 778554
  · left
    obtain ⟨Y, yx, sy, inj⟩ := OMA.WeightedLink827.rainbow_five_weighted X c size energy
    exact ⟨Y, yx, sy, (rainbow_iff Y yx).mpr inj⟩
  · right
    rw [dd, e1]
    omega


-- ===== proofs/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.H2.lean =====

-- Step Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.H2: hypothesis H2 of reduction
-- Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1
-- Credit: @mht77
--
-- REUSE. The radius colouring (Erdos827RefinedGeo.radius_coloring, after @ivillar and @Genbox)
-- and OMA.DenseMany.exchange / card_filter_prod / vertex_fiber / fan_le / Gv_card (after
-- Marcus Buffett and @lettucrisp) come from the imported reduction n_five_le.R1.H3.R3;
-- OMA.DenseManyDefH1.adj_upper_def comes from n_five_le.R1.H3.R3.H1.R1 by @bnb9001, and the
-- block `step` in fan_bound follows the block of the same name in its rainbow_def.

/- # Erdős 827: the fan bound

Fix a vertex `a` and a colour class `K` of `e` triangles at `a`. A point `b ≠ a` lies on `d_b`
triangles of `K`; `Σ_b d_b = 2 e`, and a triangle `T` of `K` has at least `Σ_{b ∈ T} (d_b - 1)`
partners in `K` on an edge through `a`. Since `2 d ≤ 2 + d (d - 1)` for every natural `d`,
`4 e ≤ 72 + (ordered adjacent pairs of K)`. With `e ≤ 36` this gives
`e (e - 1) ≤ 17 e + 9 (ordered adjacent pairs of K)`. Summing over the classes, the vertices and
using `adj_upper_def`: `E1 + 18 Def' ≤ 17 * 23310 + 18 * 22644 = 803862`. -/

namespace OMA.FanBound827
open Finset OMA.DenseMany
open scoped Classical
variable {α : Type*} [DecidableEq α]

/-- One radius class `K` at a vertex `a`, with `e` triangles: `4 e ≤ 72 + (ordered adjacent pairs in K)`.
Every other point lies on `d` triangles of `K`, and `2 d ≤ 2 + d (d - 1)`. -/
lemma class_bound (X : Finset α) (c : Finset α → ℝ) (hX : X.card = 37) {a : α} (ha : a ∈ X) (r : ℝ) :
    4 * (((X.powersetCard 3).filter (a ∈ ·)).filter (fun T => c T = r)).card ≤
      72 + ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)).filter (fun T => c T = r),
        (((X.powersetCard 3).filter (a ∈ ·)).filter
          (fun w => a ∈ g ∧ a ∈ w ∧ g ≠ w ∧ c g = c w ∧ (g ∩ w).card = 2)).card := by
  set G := (X.powersetCard 3).filter (a ∈ ·) with hG
  set K := G.filter (fun T => c T = r) with hK
  have link : ∀ T ∈ K, (X.erase a).filter (fun b => b ∈ T) = T.erase a := by
    intro T hT
    obtain ⟨hT3, -⟩ := mem_filter.mp (mem_filter.mp hT).1
    obtain ⟨tx, -⟩ := mem_powersetCard.mp hT3
    ext z
    simp only [mem_filter, mem_erase]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, tx h.2⟩, h.2⟩⟩
  have flags : ∑ b ∈ X.erase a, (K.filter (b ∈ ·)).card = 2 * K.card := by
    rw [exchange (X.erase a) K (fun b T => b ∈ T), mul_comm, ← smul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro T hT
    obtain ⟨hT3, aT⟩ := mem_filter.mp (mem_filter.mp hT).1
    rw [link T hT, card_erase_of_mem aT, (mem_powersetCard.mp hT3).2]
  have adjlow : ∀ T ∈ K, ∑ b ∈ T.erase a, ((K.filter (b ∈ ·)).card - 1) ≤
      (G.filter (fun w => a ∈ T ∧ a ∈ w ∧ T ≠ w ∧ c T = c w ∧ (T ∩ w).card = 2)).card := by
    intro T hT
    obtain ⟨hTG, cT⟩ := mem_filter.mp hT
    obtain ⟨hT3, aT⟩ := mem_filter.mp hTG
    obtain ⟨-, t3⟩ := mem_powersetCard.mp hT3
    have e1 : ∀ b ∈ T.erase a,
        (K.filter (b ∈ ·)).card - 1 = ((K.filter (b ∈ ·)).erase T).card := by
      intro b hb
      rw [card_erase_of_mem (mem_filter.mpr ⟨hT, (mem_erase.mp hb).2⟩)]
    rw [sum_congr rfl e1, ← card_biUnion]
    · apply card_le_card
      intro w hw
      obtain ⟨b, hb, hw⟩ := mem_biUnion.mp hw
      obtain ⟨wT, hw⟩ := mem_erase.mp hw
      obtain ⟨hwK, bw⟩ := mem_filter.mp hw
      obtain ⟨hwG, cw⟩ := mem_filter.mp hwK
      obtain ⟨hw3, aw⟩ := mem_filter.mp hwG
      obtain ⟨ba, bT⟩ := mem_erase.mp hb
      have w3 := (mem_powersetCard.mp hw3).2
      refine mem_filter.mpr ⟨hwG, aT, aw, Ne.symm wT, cT.trans cw.symm, ?_⟩
      have ge : 2 ≤ (T ∩ w).card := by
        have sub : ({a, b} : Finset α) ⊆ T ∩ w := by
          intro x hx
          rcases mem_insert.mp hx with rfl | hx
          · exact mem_inter.mpr ⟨aT, aw⟩
          · rw [mem_singleton.mp hx]; exact mem_inter.mpr ⟨bT, bw⟩
        have := card_le_card sub
        rwa [card_pair (Ne.symm ba)] at this
      have le : (T ∩ w).card ≤ 2 := by
        by_contra h
        have e1 := eq_of_subset_of_card_le (inter_subset_left (s₁ := T) (s₂ := w)) (by omega)
        have e2 := eq_of_subset_of_card_le (inter_subset_right (s₁ := T) (s₂ := w)) (by omega)
        exact wT (e2.symm.trans e1)
      omega
    · intro b hb b' hb' ne
      have hb2 : b ∈ T.erase a := hb
      have hb2' : b' ∈ T.erase a := hb'
      obtain ⟨ba, bT⟩ := mem_erase.mp hb2
      obtain ⟨ba', bT'⟩ := mem_erase.mp hb2'
      refine disjoint_left.mpr ?_
      intro w h1 h2
      obtain ⟨wT, h1⟩ := mem_erase.mp h1
      obtain ⟨hwK, bw⟩ := mem_filter.mp h1
      obtain ⟨-, bw'⟩ := mem_filter.mp (mem_erase.mp h2).2
      obtain ⟨hw3, aw⟩ := mem_filter.mp (mem_filter.mp hwK).1
      have w3 := (mem_powersetCard.mp hw3).2
      have c3 : ({a, b, b'} : Finset α).card = 3 :=
        card_eq_three.mpr ⟨a, b, b', Ne.symm ba, Ne.symm ba', ne, rfl⟩
      have subT : ({a, b, b'} : Finset α) ⊆ T := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact aT
        · exact bT
        · exact bT'
      have subw : ({a, b, b'} : Finset α) ⊆ w := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact aw
        · exact bw
        · exact bw'
      have eT := eq_of_subset_of_card_le subT (by omega)
      have ew := eq_of_subset_of_card_le subw (by omega)
      exact wT (ew.symm.trans eT)
  have swap : ∑ T ∈ K, ∑ b ∈ T.erase a, ((K.filter (b ∈ ·)).card - 1) =
      ∑ b ∈ X.erase a, (K.filter (b ∈ ·)).card * ((K.filter (b ∈ ·)).card - 1) := by
    have h1 : ∀ T ∈ K, ∑ b ∈ T.erase a, ((K.filter (b ∈ ·)).card - 1) =
        ∑ b ∈ X.erase a, if b ∈ T then ((K.filter (b ∈ ·)).card - 1) else 0 := by
      intro T hT
      rw [← sum_filter, link T hT]
    rw [sum_congr rfl h1, sum_comm]
    apply sum_congr rfl
    intro b _
    rw [← sum_filter, sum_const, smul_eq_mul]
  have perb : ∀ b ∈ X.erase a, 2 * (K.filter (b ∈ ·)).card ≤
      2 + (K.filter (b ∈ ·)).card * ((K.filter (b ∈ ·)).card - 1) := by
    intro b _
    generalize (K.filter (b ∈ ·)).card = d
    rcases d with _ | _ | d
    · omega
    · omega
    · have h : d + 1 + 1 - 1 = d + 1 := by omega
      rw [h]
      nlinarith
  have s1 := sum_le_sum perb
  rw [← mul_sum, flags, sum_add_distrib, sum_const, card_erase_of_mem ha, hX, smul_eq_mul,
    ← swap] at s1
  have s2 := sum_le_sum adjlow
  omega

/-- All triangles at one vertex: `Σ (class size - 1) ≤ 17 * 630 + 9 * (ordered adjacent pairs)`. -/
lemma vertex_fan (X : Finset α) (c : Finset α → ℝ) (hX : X.card = 37)
    (edges : ∀ B⊆X, B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2)
    {a : α} (ha : a ∈ X) :
    ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
        ((((X.powersetCard 3).filter (a ∈ ·)).filter (fun U => c U = c T)).card - 1) ≤
      10710 + 9 * ∑ g ∈ (X.powersetCard 3).filter (a ∈ ·),
        (((X.powersetCard 3).filter (a ∈ ·)).filter
          (fun w => a ∈ g ∧ a ∈ w ∧ g ≠ w ∧ c g = c w ∧ (g ∩ w).card = 2)).card := by
  set G := (X.powersetCard 3).filter (a ∈ ·) with hG
  have per : ∀ r ∈ G.image c,
      ∑ T ∈ G.filter (fun T => c T = r), ((G.filter (fun U => c U = c T)).card - 1) ≤
      ∑ T ∈ G.filter (fun T => c T = r), (17 + 9 * (G.filter
        (fun w => a ∈ T ∧ a ∈ w ∧ T ≠ w ∧ c T = c w ∧ (T ∩ w).card = 2)).card) := by
    intro r _
    have cb := class_bound X c hX ha r
    rw [← hG] at cb
    have e36 : (G.filter (fun T => c T = r)).card ≤ 36 := by
      have conv : G.filter (fun T => c T = r) =
          ((X.powersetCard 3).filter ({a} ⊆ ·)).filter (fun T => c T = r) := by
        congr 1
        exact filter_congr (fun T _ => singleton_subset_iff.symm)
      rw [conv]
      exact vertex_fiber X c a r 36 (fan_le X c hX edges ha r)
    have lhs : ∑ T ∈ G.filter (fun T => c T = r), ((G.filter (fun U => c U = c T)).card - 1) =
        (G.filter (fun T => c T = r)).card * ((G.filter (fun T => c T = r)).card - 1) := by
      rw [← smul_eq_mul, ← sum_const]
      apply sum_congr rfl
      intro T hT
      rw [(mem_filter.mp hT).2]
    rw [lhs, sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum]
    generalize (∑ g ∈ G.filter (fun T => c T = r), (G.filter
      (fun w => a ∈ g ∧ a ∈ w ∧ g ≠ w ∧ c g = c w ∧ (g ∩ w).card = 2)).card) = S at cb ⊢
    generalize (G.filter (fun T => c T = r)).card = e at cb e36 ⊢
    by_cases small : e ≤ 18
    · exact (Nat.mul_le_mul_left e (by omega : e - 1 ≤ 17)).trans (Nat.le_add_right _ _)
    · obtain ⟨j, rfl⟩ : ∃ j, e = 18 + j := ⟨e - 18, by omega⟩
      have h1 : (18 + j) * j ≤ 36 * j := Nat.mul_le_mul_right j (by omega)
      have h2 : 18 + j - 1 = 17 + j := by omega
      rw [h2]
      nlinarith
  have key : ∑ T ∈ G, ((G.filter (fun U => c U = c T)).card - 1) ≤
      ∑ T ∈ G, (17 + 9 * (G.filter
        (fun w => a ∈ T ∧ a ∈ w ∧ T ≠ w ∧ c T = c w ∧ (T ∩ w).card = 2)).card) := by
    calc ∑ T ∈ G, ((G.filter (fun U => c U = c T)).card - 1)
        = ∑ r ∈ G.image c, ∑ T ∈ G.filter (fun T => c T = r),
            ((G.filter (fun U => c U = c T)).card - 1) :=
          (sum_fiberwise_of_maps_to (fun p hp => mem_image_of_mem c hp) _).symm
      _ ≤ ∑ r ∈ G.image c, ∑ T ∈ G.filter (fun T => c T = r), (17 + 9 * (G.filter
            (fun w => a ∈ T ∧ a ∈ w ∧ T ≠ w ∧ c T = c w ∧ (T ∩ w).card = 2)).card) :=
          sum_le_sum per
      _ = ∑ T ∈ G, (17 + 9 * (G.filter
            (fun w => a ∈ T ∧ a ∈ w ∧ T ≠ w ∧ c T = c w ∧ (T ∩ w).card = 2)).card) :=
          sum_fiberwise_of_maps_to (fun p hp => mem_image_of_mem c hp) _
  rw [sum_add_distrib, sum_const, hG, Gv_card X hX ha, smul_eq_mul, ← mul_sum] at key
  rw [hG]
  omega

/-- Fan bound: `Σ_a Σ_T (class size - 1) + 18 * (doubled pair deficit) ≤ 803862`. -/
theorem fan_bound (X : Finset α) (c : Finset α → ℝ) (hX : X.card = 37)
    (edges : ∀ B⊆X, B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2) :
    ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
        ((((X.powersetCard 3).filter (a ∈ ·)).filter (fun U => c U = c T)).card - 1)
      + 18 * ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
          ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card)
      ≤ 803862 := by
  have sumA : ∑ a ∈ X, ∑ g ∈ (X.powersetCard 3).filter (a ∈ ·),
      (((X.powersetCard 3).filter (a ∈ ·)).filter
        (fun w => a ∈ g ∧ a ∈ w ∧ g ≠ w ∧ c g = c w ∧ (g ∩ w).card = 2)).card ≤
      2 * ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
        (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2)).card := by
    have step (a : α) : ∑ g ∈ (X.powersetCard 3).filter (a ∈ ·),
        (((X.powersetCard 3).filter (a ∈ ·)).filter
          (fun w => a ∈ g ∧ a ∈ w ∧ g ≠ w ∧ c g = c w ∧ (g ∩ w).card = 2)).card =
        ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x =>
          a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2)).card := by
      rw [card_filter_prod (X.powersetCard 3) (X.powersetCard 3)
        (fun u v => a ∈ u ∧ a ∈ v ∧ u ≠ v ∧ c u = c v ∧ (u ∩ v).card = 2)]
      rw [← sum_filter_add_sum_filter_not (X.powersetCard 3) (a ∈ ·)]
      have z : ∑ g ∈ (X.powersetCard 3).filter (fun g => ¬ a ∈ g),
          ((X.powersetCard 3).filter
            (fun v => a ∈ g ∧ a ∈ v ∧ g ≠ v ∧ c g = c v ∧ (g ∩ v).card = 2)).card = 0 := by
        apply sum_eq_zero
        intro g hg
        apply card_eq_zero.mpr
        apply filter_eq_empty_iff.mpr
        intro x _ h
        exact (mem_filter.mp hg).2 h.1
      rw [z, add_zero]
      apply sum_congr rfl
      intro g hg
      congr 1
      ext x
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.2.1⟩, h.2⟩⟩
    simp only [step]
    rw [exchange X (X.powersetCard 3 ×ˢ X.powersetCard 3)
      (fun a x => a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2)]
    calc ∑ x ∈ X.powersetCard 3 ×ˢ X.powersetCard 3, (X.filter (fun a =>
            a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2)).card
        ≤ ∑ x ∈ X.powersetCard 3 ×ˢ X.powersetCard 3,
            (if x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2 then 2 else 0) := by
          apply sum_le_sum
          intro x _
          split_ifs with h
          · rw [← h.2.2]
            apply card_le_card
            intro z hz
            obtain ⟨-, z1, z2, -⟩ := mem_filter.mp hz
            exact mem_inter.mpr ⟨z1, z2⟩
          · apply le_of_eq
            apply card_eq_zero.mpr
            apply filter_eq_empty_iff.mpr
            intro z _ hz
            exact h ⟨Ne.symm hz.2.2.1, hz.2.2.2.1.symm, hz.2.2.2.2⟩
      _ = 2 * ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
            (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2)).card := by
          rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
  have up := OMA.DenseManyDefH1.adj_upper_def X c hX edges
  have tot := sum_le_sum (fun a ha => vertex_fan X c hX edges ha)
  rw [sum_add_distrib, sum_const, hX, smul_eq_mul, ← mul_sum] at tot
  omega

end OMA.FanBound827

open Finset EuclideanGeometry Erdos827 in
open scoped Classical in
theorem OMA.Leaf_R1_H3_R3_H1_R1_H2_R1_H2 : OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1.H2 := by
  intro X size gp
  obtain ⟨c, track, cap⟩ := Erdos827RefinedGeo.radius_coloring X gp
  have same : ∀ T ∈ X.powersetCard 3, ∀ U ∈ X.powersetCard 3,
      ((∃ s, OnCircleOfRadius T s ∧ OnCircleOfRadius U s) ↔ c U = c T) := by
    intro T hT U hU
    obtain ⟨tx, t3⟩ := mem_powersetCard.mp hT
    obtain ⟨ux, u3⟩ := mem_powersetCard.mp hU
    constructor
    · rintro ⟨s, hs, hs'⟩
      exact ((track U ux u3 s).mpr hs').trans ((track T tx t3 s).mpr hs).symm
    · intro e
      exact ⟨c T, (track T tx t3 (c T)).mp rfl, (track U ux u3 (c T)).mp e⟩
  have e1 : (∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
      (((X.powersetCard 3).filter (fun U => a ∈ U ∧
        ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 1)) =
      ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
        ((((X.powersetCard 3).filter (a ∈ ·)).filter (fun U => c U = c T)).card - 1) := by
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro T hT
    obtain ⟨hT3, -⟩ := mem_filter.mp hT
    congr 2
    ext U
    simp only [mem_filter]
    constructor
    · rintro ⟨hU, bU, h⟩
      exact ⟨⟨hU, bU⟩, (same T hT3 U hU).mp h⟩
    · rintro ⟨⟨hU, bU⟩, h⟩
      exact ⟨hU, bU, (same T hT3 U hU).mpr h⟩
  have defeq : (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
        ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) =
      ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
        ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card) := by
    apply sum_congr rfl
    intro B _
    congr 2
    apply filter_congr
    intro x hx
    obtain ⟨h1, h2⟩ := mem_product.mp hx
    rw [same x.1 (mem_filter.mp h1).1 x.2 (mem_filter.mp h2).1]
  rw [e1, defeq]
  exact OMA.FanBound827.fan_bound X c size cap


-- ===== reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.H3.R2.lean =====

-- Reduction Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.H3.R2 of step Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.H3
-- Credit: @dennisjtaylor

/- # Erdős 827, the dense-radii step: a rich rectangular conic or none

A rectangular conic (a rectangular hyperbola or a pair of perpendicular lines) is the zero set of
`A (x² - y²) + 2 B x y + D x + E y + F` with `(A, B) ≠ 0`. Its centre is
`c = (-(A D + B E), A E - B D) / (2 (A² + B²))`, and two points `p`, `q` are symmetric about `c`
exactly when `(A² + B²)(p₀ + q₀) + (A D + B E) = 0` and `(A² + B²)(p₁ + q₁) - (A E - B D) = 0`.

* The first hypothesis (rich case): a set in general position containing 13 points on one
  rectangular conic, no two of them symmetric about its centre, has five points with distinct
  circumradii. No bound on the size of the set is assumed.
* The second hypothesis (poor case): the step itself, for the configurations in which every
  such centre-free subset of a rectangular conic has at most 12 points.

The theorem splits on whether a subset of 13 or more such points exists. -/

namespace OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1_H3_R2
open Finset EuclideanGeometry Erdos827
open scoped Classical

/-- Rich case: 13 points of a set in general position on one rectangular conic, no two of them
symmetric about its centre, give five points with distinct circumradii. -/
def H1 : Prop := ∀ (X : Finset ℝ²), InGeneralPosition (X : Set ℝ²) →
  ∀ (A B D E F : ℝ), (A ≠ 0 ∨ B ≠ 0) →
  ∀ Z ⊆ X, 13 ≤ Z.card →
  (∀ p ∈ Z, A * (p 0 ^ 2 - p 1 ^ 2) + 2 * B * (p 0 * p 1) + D * p 0 + E * p 1 + F = 0) →
  (∀ p ∈ Z, ∀ q ∈ Z, p ≠ q →
    (A ^ 2 + B ^ 2) * (p 0 + q 0) + (A * D + B * E) ≠ 0 ∨
    (A ^ 2 + B ^ 2) * (p 1 + q 1) - (A * E - B * D) ≠ 0) →
  ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

/-- Poor case: the step of `n_five_le.R1.H3.R3.H1.R1.H2.R1` (count, hull, weighted link and fan
inequalities, a vertex with two distinct dense radii) for the 37-point sets in which every subset
of a rectangular conic with no two points symmetric about its centre has at most 12 points. -/
def H2 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  (∀ (A B D E F : ℝ), (A ≠ 0 ∨ B ≠ 0) → ∀ Z ⊆ X,
    (∀ p ∈ Z, A * (p 0 ^ 2 - p 1 ^ 2) + 2 * B * (p 0 * p 1) + D * p 0 + E * p 1 + F = 0) →
    (∀ p ∈ Z, ∀ q ∈ Z, p ≠ q →
      (A ^ 2 + B ^ 2) * (p 0 + q 0) + (A * D + B * E) ≠ 0 ∨
      (A ^ 2 + B ^ 2) * (p 1 + q 1) - (A * E - B * D) ≠ 0) →
    Z.card ≤ 12) →
  23310 + 21 * (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
  ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
  ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) ≤
  ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
  (((X.powersetCard 3).filter (fun U => a ∈ U ∧
  ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12) →
  38 * (X.filter (fun x => x ∉ convexHull ℝ ((X.erase x : Finset ℝ²) : Set ℝ²))).card ≤
  222 + ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
  ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
  ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card) →
  778554 ≤ 46 * ((X.powersetCard 4).filter (fun Q => ¬ HasDistinctCircumradii Q)).card +
  ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
  (((X.powersetCard 3).filter (fun U => a ∈ U ∧
  ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 1) →
  (∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
  (((X.powersetCard 3).filter (fun U => a ∈ U ∧
  ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 1)) +
  18 * (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
  ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
  ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) ≤ 803862 →
  (∃ a ∈ X, ∃ r s : ℝ, r ≠ s ∧
  13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) r)).card ∧
  13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) s)).card) →
  ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

theorem main : H1 → H2 → OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1.H3 := by
  intro rich poor X size gp count hull energy fan two
  by_cases found : ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y
  · exact found
  · refine poor X size gp ?_ count hull energy fan two
    intro A B D E F hAB Z hZ hcon hsym
    by_contra hbig
    exact found (rich X gp A B D E F hAB Z hZ (by omega) hcon hsym)

end OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1_H3_R2


-- ===== proofs/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.H3.R2.H1.lean =====

/-
# Five points with distinct circumradii on a rectangular conic

In fact ten points suffice when there are no opposite pairs. Translate to
the centre and use orthogonal linear factors to obtain a chart U V = K.
The degenerate case is two lines. Otherwise U² distinguishes all the
points since the other point with the same square would be opposite.
This permits use of the ten-value part of the normalized chart argument.

For normalized squared coordinates x,y,z the score is four times the
squared circumradius. Among ten ordered values one can choose seven,
exchanging the chart axes if necessary, so the scores increase on the
comparisons needed below. For any two nested pairs at most one apex
can give a tie. OrderedSeven.seven checks the remaining finite choices.
The two source blocks below adapt the selection proof and the change
of coordinates from the other branch. The radius coloring is supplied
by the current branch's Erdos827RefinedGeo.radius_coloring.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H2.R1.H4.R1.H1.lean (via LTS Wiki)
namespace OrderedSeven
def Increasing (f : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ a b c d e g : ℕ, (a < b ∧ b < c ∧ c < 7 ∧ d < e ∧ e < g ∧ g < 7 ∧ 4 ≤ g ∧
    a ≤ d ∧ b ≤ e ∧ c ≤ g ∧ (a < d ∨ b < e ∨ c < g)) → f a b c < f d e g

def Labels (f : ℕ → ℕ → ℕ → ℝ) (a b c d e : ℕ) : List ℝ :=
  [f a b c, f a b d, f a b e, f a c d, f a c e, f a d e, f b c d, f b c e, f b d e, f c d e]

private theorem split5 {A B C D E : Prop} (s : A ∨ B ∨ C ∨ D ∨ E)
    (a : A → False) (b : B → False) (c : C → False) (d : D → False) (e : E → False) : False :=
  s.elim a fun h => h.elim b fun h => h.elim c fun h => h.elim d e

set_option maxHeartbeats 2000000 in
private theorem collisions (f : ℕ → ℕ → ℕ → ℝ) (mono : Increasing f)
    (no : ¬ ∃ a b c d e : ℕ, (a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < 7 ∧ 4 ≤ d) ∧ (Labels f a b c d e).Nodup)
    (a b c d e : ℕ) (h : a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < 7 ∧ 4 ≤ d) :
    f a b e = f a c d ∨ f a b e = f b c d ∨ f a c e = f b c d ∨ f a d e = f b c d ∨ f a d e = f b c e := by
  by_contra hn
  push Not at hn
  obtain ⟨g0,g1,g2,g3,g4⟩ := hn
  apply no
  refine ⟨a,b,c,d,e,h,?_⟩
  have n01 : f a b c ≠ f a b d := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n02 : f a b c ≠ f a b e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n03 : f a b c ≠ f a c d := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n04 : f a b c ≠ f a c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n05 : f a b c ≠ f a d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n06 : f a b c ≠ f b c d := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n07 : f a b c ≠ f b c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n08 : f a b c ≠ f b d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n09 : f a b c ≠ f c d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n12 : f a b d ≠ f a b e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n13 : f a b d ≠ f a c d := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n14 : f a b d ≠ f a c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n15 : f a b d ≠ f a d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n16 : f a b d ≠ f b c d := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n17 : f a b d ≠ f b c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n18 : f a b d ≠ f b d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n19 : f a b d ≠ f c d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n24 : f a b e ≠ f a c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n25 : f a b e ≠ f a d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n27 : f a b e ≠ f b c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n28 : f a b e ≠ f b d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n29 : f a b e ≠ f c d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n34 : f a c d ≠ f a c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n35 : f a c d ≠ f a d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n36 : f a c d ≠ f b c d := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n37 : f a c d ≠ f b c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n38 : f a c d ≠ f b d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n39 : f a c d ≠ f c d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n45 : f a c e ≠ f a d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n47 : f a c e ≠ f b c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n48 : f a c e ≠ f b d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n49 : f a c e ≠ f c d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n58 : f a d e ≠ f b d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n59 : f a d e ≠ f c d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n67 : f b c d ≠ f b c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n68 : f b c d ≠ f b d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n69 : f b c d ≠ f c d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n78 : f b c e ≠ f b d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n79 : f b c e ≠ f c d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n89 : f b d e ≠ f c d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  simp only [Labels, List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true,
    not_or, List.nodup_nil, and_true]
  repeat' first | constructor | assumption

noncomputable def placed (f : ℕ → ℕ → ℕ → ℝ) (i j a : ℕ) : ℝ :=
  if a < i then f a i j else if a < j then f i a j else f i j a

def Unique (f : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ i j k l a b : ℕ, (i < j ∧ j < k ∧ k < l ∧ l < 7 ∧ a < 7 ∧ b < 7 ∧ a ≠ b) →
    placed f i l a = placed f j k a → placed f i l b = placed f j k b → False

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem seven (f : ℕ → ℕ → ℕ → ℝ) (mono : Increasing f) (unq : Unique f) :
    ∃ a b c d e : ℕ, (a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < 7 ∧ 4 ≤ d) ∧ (Labels f a b c d e).Nodup := by
  by_contra no
  have c01245 := collisions f mono no 0 1 2 4 5 (by decide)
  have c01246 := collisions f mono no 0 1 2 4 6 (by decide)
  have c01256 := collisions f mono no 0 1 2 5 6 (by decide)
  have c01345 := collisions f mono no 0 1 3 4 5 (by decide)
  have c01346 := collisions f mono no 0 1 3 4 6 (by decide)
  have c01356 := collisions f mono no 0 1 3 5 6 (by decide)
  have c01456 := collisions f mono no 0 1 4 5 6 (by decide)
  have c02345 := collisions f mono no 0 2 3 4 5 (by decide)
  have c02346 := collisions f mono no 0 2 3 4 6 (by decide)
  have c02356 := collisions f mono no 0 2 3 5 6 (by decide)
  have c02456 := collisions f mono no 0 2 4 5 6 (by decide)
  have c03456 := collisions f mono no 0 3 4 5 6 (by decide)
  have c12345 := collisions f mono no 1 2 3 4 5 (by decide)
  have c12346 := collisions f mono no 1 2 3 4 6 (by decide)
  have c12356 := collisions f mono no 1 2 3 5 6 (by decide)
  have c12456 := collisions f mono no 1 2 4 5 6 (by decide)
  have c13456 := collisions f mono no 1 3 4 5 6 (by decide)
  have c23456 := collisions f mono no 2 3 4 5 6 (by decide)
  have h016_026 := mono 0 1 6 0 2 6 (by decide)
  have h035_135 := mono 0 3 5 1 3 5 (by decide)
  have h035_045 := mono 0 3 5 0 4 5 (by decide)
  have h035_145 := mono 0 3 5 1 4 5 (by decide)
  have h035_245 := mono 0 3 5 2 4 5 (by decide)
  have h046_056 := mono 0 4 6 0 5 6 (by decide)
  have h145_245 := mono 1 4 5 2 4 5 (by decide)
  have h145_246 := mono 1 4 5 2 4 6 (by decide)
  have h134_235 := mono 1 3 4 2 3 5 (by decide)
  have h234_235 := mono 2 3 4 2 3 5 (by decide)
  have h126_136 := mono 1 2 6 1 3 6 (by decide)
  have h126_146 := mono 1 2 6 1 4 6 (by decide)
  have h034_035 := mono 0 3 4 0 3 5 (by decide)
  have h024_025 := mono 0 2 4 0 2 5 (by decide)
  have h124_234 := mono 1 2 4 2 3 4 (by decide)
  have h124_245 := mono 1 2 4 2 4 5 (by decide)
  have h235_245 := mono 2 3 5 2 4 5 (by decide)
  have h135_345 := mono 1 3 5 3 4 5 (by decide)
  have h245_345 := mono 2 4 5 3 4 5 (by decide)
  have h146_346 := mono 1 4 6 3 4 6 (by decide)
  have h015_026 := mono 0 1 5 0 2 6 (by decide)
  have h025_026 := mono 0 2 5 0 2 6 (by decide)
  have h125_135 := mono 1 2 5 1 3 5 (by decide)
  have h234_245 := mono 2 3 4 2 4 5 (by decide)
  have h046_146 := mono 0 4 6 1 4 6 (by decide)
  have h046_156 := mono 0 4 6 1 5 6 (by decide)
  have h134_234 := mono 1 3 4 2 3 4 (by decide)
  have h026_126 := mono 0 2 6 1 2 6 (by decide)
  have h026_136 := mono 0 2 6 1 3 6 (by decide)
  have h026_146 := mono 0 2 6 1 4 6 (by decide)
  have h146_156 := mono 1 4 6 1 5 6 (by decide)
  have h134_145 := mono 1 3 4 1 4 5 (by decide)
  have h134_245 := mono 1 3 4 2 4 5 (by decide)
  have h236_246 := mono 2 3 6 2 4 6 (by decide)
  have h036_136 := mono 0 3 6 1 3 6 (by decide)
  have h036_146 := mono 0 3 6 1 4 6 (by decide)
  have h146_246 := mono 1 4 6 2 4 6 (by decide)
  have h024_125 := mono 0 2 4 1 2 5 (by decide)
  have h124_125 := mono 1 2 4 1 2 5 (by decide)
  have h016_046 := mono 0 1 6 0 4 6 (by decide)
  have h025_125 := mono 0 2 5 1 2 5 (by decide)
  have h134_135 := mono 1 3 4 1 3 5 (by decide)
  have h025_046 := mono 0 2 5 0 4 6 (by decide)
  have h035_046 := mono 0 3 5 0 4 6 (by decide)
  have h045_046 := mono 0 4 5 0 4 6 (by decide)
  have h135_235 := mono 1 3 5 2 3 5 (by decide)
  have h126_236 := mono 1 2 6 2 3 6 (by decide)
  have h124_135 := mono 1 2 4 1 3 5 (by decide)
  have h016_036 := mono 0 1 6 0 3 6 (by decide)
  have h125_146 := mono 1 2 5 1 4 6 (by decide)
  have h135_145 := mono 1 3 5 1 4 5 (by decide)
  have h135_146 := mono 1 3 5 1 4 6 (by decide)
  have h015_016 := mono 0 1 5 0 1 6 (by decide)
  have h034_134 := mono 0 3 4 1 3 4 (by decide)
  have h026_036 := mono 0 2 6 0 3 6 (by decide)
  have h235_236 := mono 2 3 5 2 3 6 (by decide)
  have h136_146 := mono 1 3 6 1 4 6 (by decide)
  have h056_156 := mono 0 5 6 1 5 6 (by decide)
  have h246_346 := mono 2 4 6 3 4 6 (by decide)
  have h136_236 := mono 1 3 6 2 3 6 (by decide)
  have h036_046 := mono 0 3 6 0 4 6 (by decide)
  have h145_345 := mono 1 4 5 3 4 5 (by decide)
  have h136_346 := mono 1 3 6 3 4 6 (by decide)
  have h136_246 := mono 1 3 6 2 4 6 (by decide)
  have h034_235 := mono 0 3 4 2 3 5 (by decide)
  have h026_046 := mono 0 2 6 0 4 6 (by decide)
  have h025_035 := mono 0 2 5 0 3 5 (by decide)
  have h024_035 := mono 0 2 4 0 3 5 (by decide)
  have h124_134 := mono 1 2 4 1 3 4 (by decide)
  have h024_034 := mono 0 2 4 0 3 4 (by decide)
  have h024_134 := mono 0 2 4 1 3 4 (by decide)
  have h125_235 := mono 1 2 5 2 3 5 (by decide)
  have h036_056 := mono 0 3 6 0 5 6 (by decide)
  have h036_156 := mono 0 3 6 1 5 6 (by decide)
  have h134_236 := mono 1 3 4 2 3 6 (by decide)
  have h124_236 := mono 1 2 4 2 3 6 (by decide)
  have h025_135 := mono 0 2 5 1 3 5 (by decide)
  have h016_056 := mono 0 1 6 0 5 6 (by decide)
  have h024_135 := mono 0 2 4 1 3 5 (by decide)
  have h235_345 := mono 2 3 5 3 4 5 (by decide)
  have h034_045 := mono 0 3 4 0 4 5 (by decide)
  have h034_145 := mono 0 3 4 1 4 5 (by decide)
  have h045_245 := mono 0 4 5 2 4 5 (by decide)
  have h235_246 := mono 2 3 5 2 4 6 (by decide)
  have h235_346 := mono 2 3 5 3 4 6 (by decide)
  have h135_245 := mono 1 3 5 2 4 5 (by decide)
  have h236_346 := mono 2 3 6 3 4 6 (by decide)
  have h025_045 := mono 0 2 5 0 4 5 (by decide)
  have h125_245 := mono 1 2 5 2 4 5 (by decide)
  have h234_345 := mono 2 3 4 3 4 5 (by decide)
  have h015_025 := mono 0 1 5 0 2 5 (by decide)
  have h125_236 := mono 1 2 5 2 3 6 (by decide)
  have h025_145 := mono 0 2 5 1 4 5 (by decide)
  have h026_156 := mono 0 2 6 1 5 6 (by decide)
  have h124_235 := mono 1 2 4 2 3 5 (by decide)
  have h015_046 := mono 0 1 5 0 4 6 (by decide)
  have h046_246 := mono 0 4 6 2 4 6 (by decide)
  have h046_256 := mono 0 4 6 2 5 6 (by decide)
  have h045_145 := mono 0 4 5 1 4 5 (by decide)
  have h025_126 := mono 0 2 5 1 2 6 (by decide)
  have h135_236 := mono 1 3 5 2 3 6 (by decide)
  exact (split5 c02356
    (fun e0 => (split5 c01356
      (fun e => (ne_of_lt (LT.lt.trans_eq h016_026 e0) e))
      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h016_026 e0) h035_135) e))
      (fun e1 => (split5 c01456
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h016_026 e0) h035_045) e))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h016_026 e0) h035_145) e))
        (fun e => (unq 0 1 5 6 3 4 (by decide) e1 e))
        (fun e2 => (split5 c02456
          (fun e => (ne_of_lt (Eq.trans_lt e0 h035_045) e))
          (fun e => (ne_of_lt (Eq.trans_lt e0 h035_245) e))
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_056 e2) h145_245) e))
          (fun e => (ne_of_lt (Eq.trans_lt e2 h145_245) e))
          (fun e => (ne_of_lt (Eq.trans_lt e2 h145_246) e))))
        (fun e2 => (split5 c01256
          (fun e3 => (split5 c02456
            (fun e => (ne_of_lt (Eq.trans_lt e0 h035_045) e))
            (fun e => (ne_of_lt (Eq.trans_lt e0 h035_245) e))
            (fun e4 => (split5 c12356
              (fun e => (unq 2 3 5 6 0 1 (by decide) e0 e))
              (fun e5 => (split5 c12346
                (fun e => (ne_of_lt (LT.lt.trans_eq h134_235 (Eq.symm e5)) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans_eq h234_235 (Eq.symm e5)) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e5)) h126_136) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e5)) h126_146) (Eq.symm e)))
                (fun e6 => (split5 c02346
                  (fun e => (ne_of_lt (LT.lt.trans_eq h034_035 (Eq.symm e0)) (Eq.symm e)))
                  (fun e7 => (split5 c03456
                    (fun e8 => (split5 c01246
                      (fun e => (ne_of_lt (LT.lt.trans_eq h024_025 (Eq.symm e3)) (Eq.symm e)))
                      (fun e9 => (unq 0 1 4 5 2 6 (by decide) (Eq.trans (Eq.symm e3) e9) e2))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h124_234 (Eq.symm e7)) (Eq.symm e)))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h124_245 (Eq.symm e4)) (Eq.symm e)))
                      (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt e5 h235_245) (Eq.symm e4)) (Eq.symm e)))))
                    (fun e => (ne_of_lt (Eq.trans_lt e1 h135_345) e))
                    (fun e => (ne_of_lt (Eq.trans_lt e4 h245_345) e))
                    (fun e => (unq 0 3 4 6 2 5 (by decide) e7 e))
                    (fun e => (ne_of_lt (Eq.trans_lt e2 h146_346) e))))
                  (fun e7 => (split5 c01246
                    (fun e => (ne_of_lt (LT.lt.trans_eq h024_025 (Eq.symm e3)) (Eq.symm e)))
                    (fun e => (unq 0 2 4 6 1 3 (by decide) e e7))
                    (fun e8 => (split5 c01245
                      (fun e9 => (unq 1 2 4 5 0 3 (by decide) e9 (Eq.trans (Eq.symm e1) e7)))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h015_026 e8) e))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h025_026 e8) e))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e8) e0) h035_045) (Eq.symm e)))
                      (fun e9 => (split5 c03456
                        (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt e9 h125_135) (Eq.symm e1)) (Eq.symm e)))
                        (fun e => (ne_of_lt (Eq.trans_lt e1 h135_345) e))
                        (fun e => (ne_of_lt (Eq.trans_lt e4 h245_345) e))
                        (fun e10 => (unq 1 3 5 6 2 4 (by decide) e5 (Eq.trans (Eq.symm e2) e10)))
                        (fun e => (ne_of_lt (Eq.trans_lt e2 h146_346) e))))))
                    (fun e => (ne_of_lt (LT.lt.trans_eq h124_245 (Eq.symm e4)) (Eq.symm e)))
                    (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt e5 h235_245) (Eq.symm e4)) (Eq.symm e)))))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h234_245 (Eq.symm e4)) (Eq.symm e)))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h046_146 e6) e))))))
              (fun e => (unq 1 2 5 6 0 3 (by decide) e3 e))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h235_245 (Eq.symm e4)) h046_156) (Eq.symm e)))
              (fun e5 => (split5 c02346
                (fun e => (ne_of_lt (LT.lt.trans_eq h034_035 (Eq.symm e0)) (Eq.symm e)))
                (fun e6 => (split5 c12346
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_234 (Eq.symm e6)) h026_126) (Eq.symm e)))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e6) h026_126) (Eq.symm e)))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e6) h026_136) (Eq.symm e)))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e6) h026_146) (Eq.symm e)))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h146_156 e5) e))))
                (fun e6 => (split5 c12346
                  (fun e7 => (split5 c12456
                    (fun e => (ne_of_lt (Eq.trans_lt e7 h134_145) e))
                    (fun e => (ne_of_lt (Eq.trans_lt e7 h134_245) e))
                    (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e4) h046_146) (Eq.symm e)))
                    (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e4) h046_156) (Eq.symm e)))
                    (fun e => (ne_of_lt (Eq.trans_lt e5 h236_246) e))))
                  (fun e7 => (unq 2 3 5 6 0 1 (by decide) e0 (Eq.trans (Eq.trans e7 (Eq.symm e6)) e1)))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e6) h036_136) (Eq.symm e)))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e6) h036_146) (Eq.symm e)))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h146_156 e5) e))))
                (fun e => (ne_of_lt (LT.lt.trans_eq h234_245 (Eq.symm e4)) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans_eq h046_156 e5) e))))))
            (fun e4 => (unq 1 2 5 6 0 4 (by decide) e3 (Eq.trans (Eq.symm e2) e4)))
            (fun e => (ne_of_lt (Eq.trans_lt e2 h146_246) e))))
          (fun e3 => (split5 c02456
            (fun e => (ne_of_lt (Eq.trans_lt e0 h035_045) e))
            (fun e => (ne_of_lt (Eq.trans_lt e0 h035_245) e))
            (fun e => (unq 0 2 5 6 1 4 (by decide) e3 e))
            (fun e4 => (split5 c03456
              (fun e5 => (split5 c01246
                (fun e => (ne_of_lt (LT.lt.trans_eq h024_125 (Eq.symm e3)) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans_eq h124_125 (Eq.symm e3)) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_125 (Eq.symm e3)) h016_026) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_125 (Eq.symm e3)) h016_046) (Eq.symm e)))
                (fun e6 => (split5 c01245
                  (fun e7 => (split5 c02346
                    (fun e => (ne_of_lt (LT.lt.trans_eq h034_035 (Eq.symm e0)) (Eq.symm e)))
                    (fun e8 => (split5 c12346
                      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_234 (Eq.symm e8)) h026_126) (Eq.symm e)))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e8) h026_126) (Eq.symm e)))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e8) h026_136) (Eq.symm e)))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e8) h026_146) (Eq.symm e)))
                      (fun e9 => (unq 3 4 5 6 0 2 (by decide) e5 (Eq.trans (Eq.trans (Eq.symm e9) (Eq.symm e2)) e4)))))
                    (fun e => (unq 0 2 4 6 3 5 (by decide) e e4))
                    (fun e8 => (split5 c02345
                      (fun e9 => (split5 c01346
                        (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt (Eq.symm e9) h025_125) (Eq.symm e3)) (Eq.symm e)))
                        (fun e10 => (unq 2 3 4 5 0 1 (by decide) e9 (Eq.trans (Eq.symm e3) e10)))
                        (fun e => (ne_of_lt (LT.lt.trans_eq h134_135 (Eq.symm e1)) (Eq.symm e)))
                        (fun e => (ne_of_lt (LT.lt.trans_eq h134_234 (Eq.symm e8)) (Eq.symm e)))
                        (fun e => (ne_of_lt (Eq.trans_lt e6 h126_136) e))))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h025_046 e8) e))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h035_046 e8) e))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h045_046 e8) e))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e5) e1) h135_235) e))))
                    (fun e => (ne_of_lt (Eq.trans_lt e6 h126_236) e))))
                  (fun e7 => (split5 c02346
                    (fun e => (ne_of_lt (LT.lt.trans_eq h034_035 (Eq.symm e0)) (Eq.symm e)))
                    (fun e8 => (unq 0 2 4 5 1 3 (by decide) e7 (Eq.trans (Eq.symm e0) e8)))
                    (fun e => (unq 0 2 4 6 3 5 (by decide) e e4))
                    (fun e8 => (split5 c02345
                      (fun e9 => (split5 c01346
                        (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt (Eq.symm e9) h025_125) (Eq.symm e3)) (Eq.symm e)))
                        (fun e10 => (unq 2 3 4 5 0 1 (by decide) e9 (Eq.trans (Eq.symm e3) e10)))
                        (fun e => (ne_of_lt (LT.lt.trans_eq h134_135 (Eq.symm e1)) (Eq.symm e)))
                        (fun e => (ne_of_lt (LT.lt.trans_eq h134_234 (Eq.symm e8)) (Eq.symm e)))
                        (fun e => (ne_of_lt (Eq.trans_lt e6 h126_136) e))))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h025_046 e8) e))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h035_046 e8) e))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h045_046 e8) e))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e5) e1) h135_235) e))))
                    (fun e => (ne_of_lt (Eq.trans_lt e6 h126_236) e))))
                  (fun e => (unq 0 1 4 5 2 6 (by decide) e e2))
                  (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h124_135 (Eq.symm e1)) e5) (Eq.symm e)))
                  (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt (Eq.symm e3) h016_036) e5) (Eq.symm e)))))))
              (fun e => (ne_of_lt (Eq.trans_lt e1 h135_345) e))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_056 e4) h245_345) e))
              (fun e => (ne_of_lt (Eq.trans_lt e4 h245_345) e))
              (fun e => (ne_of_lt (Eq.trans_lt e2 h146_346) e))))
            (fun e => (ne_of_lt (Eq.trans_lt e2 h146_246) e))))
          (fun e => (unq 0 1 5 6 2 3 (by decide) e e1))
          (fun e => (ne_of_lt (LT.lt.trans_eq h125_146 (Eq.symm e2)) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans_eq h126_146 (Eq.symm e2)) (Eq.symm e)))))))
      (fun e1 => (split5 c01456
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h016_026 e0) h035_045) e))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h016_026 e0) h035_145) e))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_056 e1) h135_145) e))
        (fun e => (ne_of_lt (Eq.trans_lt e1 h135_145) e))
        (fun e => (ne_of_lt (Eq.trans_lt e1 h135_146) e))))
      (fun e1 => (split5 c01456
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h016_026 e0) h035_045) e))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h016_026 e0) h035_145) e))
        (fun e2 => (split5 c02456
          (fun e => (ne_of_lt (Eq.trans_lt e0 h035_045) e))
          (fun e => (ne_of_lt (Eq.trans_lt e0 h035_245) e))
          (fun e => (ne_of_lt (Eq.trans_lt e2 h145_245) e))
          (fun e3 => (split5 c03456
            (fun e4 => (split5 c02346
              (fun e => (ne_of_lt (LT.lt.trans_eq h034_035 (Eq.symm e0)) (Eq.symm e)))
              (fun e5 => (split5 c12346
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_234 (Eq.symm e5)) h026_126) (Eq.symm e)))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e5) h026_126) (Eq.symm e)))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e5) h026_136) (Eq.symm e)))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e5) h026_146) (Eq.symm e)))
                (fun e6 => (split5 c12356
                  (fun e => (unq 2 3 5 6 0 1 (by decide) e0 e))
                  (fun e7 => (split5 c01346
                    (fun e8 => (split5 c01345
                      (fun e => (ne_of_lt (LT.lt.trans_eq h015_016 e8) e))
                      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h015_016 e8) h034_134) e))
                      (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h134_234 (Eq.symm e5)) e0) (Eq.symm e)))
                      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (LT.lt.trans_eq h134_234 (Eq.symm e5)) e0) h035_045) (Eq.symm e)))
                      (fun e9 => (unq 0 1 5 6 3 4 (by decide) (Eq.trans e4 e9) e2))))
                    (fun e => (unq 0 3 4 6 1 2 (by decide) e e5))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_234 (Eq.symm e5)) h026_036) (Eq.symm e)))
                    (fun e => (ne_of_lt (LT.lt.trans_eq h134_145 (Eq.symm e2)) (Eq.symm e)))
                    (fun e => (ne_of_lt (LT.lt.trans_eq h046_056 e1) e))))
                  (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h235_245 (Eq.symm e3)) e1) (Eq.symm e)))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h235_236 (Eq.symm e6)) h146_156) (Eq.symm e)))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e6) h146_156) (Eq.symm e)))))))
              (fun e => (unq 0 2 4 6 3 5 (by decide) e e3))
              (fun e5 => (split5 c02345
                (fun e6 => (split5 c12356
                  (fun e => (unq 2 3 5 6 0 1 (by decide) e0 e))
                  (fun e7 => (split5 c12346
                    (fun e => (ne_of_lt (LT.lt.trans_eq h134_235 (Eq.symm e7)) (Eq.symm e)))
                    (fun e => (ne_of_lt (LT.lt.trans_eq h234_235 (Eq.symm e7)) (Eq.symm e)))
                    (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt (Eq.symm e5) h046_056) e1) (Eq.symm e)))
                    (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e5) h046_146) (Eq.symm e)))
                    (fun e8 => (split5 c12456
                      (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt (Eq.trans (Eq.symm e2) e5) h234_235) (Eq.symm e7)) (Eq.symm e)))
                      (fun e => (ne_of_lt (Eq.trans_lt e7 h235_245) e))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e3) e1) h136_146) (Eq.symm e)))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e3) h056_156) (Eq.symm e)))
                      (fun e9 => (split5 c13456
                        (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt (Eq.symm e2) h046_056) e1) (Eq.symm e)))
                        (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e1) e3) h245_345) e))
                        (fun e => (unq 1 3 5 6 2 4 (by decide) e7 e))
                        (fun e10 => (unq 2 3 5 6 0 4 (by decide) e0 (Eq.trans (Eq.symm e9) e10)))
                        (fun e => (ne_of_lt (Eq.trans_lt e9 h246_346) e))))))))
                  (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h235_245 (Eq.symm e3)) e1) (Eq.symm e)))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h235_245 (Eq.symm e3)) h056_156) (Eq.symm e)))
                  (fun e7 => (unq 1 2 3 5 4 6 (by decide) (Eq.trans (Eq.symm e2) e5) e7))))
                (fun e => (ne_of_lt (LT.lt.trans_eq h025_046 e5) e))
                (fun e => (ne_of_lt (LT.lt.trans_eq h035_046 e5) e))
                (fun e => (ne_of_lt (LT.lt.trans_eq h045_046 e5) e))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h045_046 e5) h234_235) e))))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_056 e1) h136_236) e))))
            (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h036_046 e2) h145_345) e))
            (fun e => (ne_of_lt (Eq.trans_lt e2 h145_345) e))
            (fun e => (ne_of_lt (Eq.trans_lt e3 h245_345) e))
            (fun e => (ne_of_lt (Eq.trans_lt e1 h136_346) e))))
          (fun e => (ne_of_lt (Eq.trans_lt e1 h136_246) e))))
        (fun e2 => (split5 c02456
          (fun e => (ne_of_lt (Eq.trans_lt e0 h035_045) e))
          (fun e => (ne_of_lt (Eq.trans_lt e0 h035_245) e))
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_056 e2) h145_245) e))
          (fun e => (ne_of_lt (Eq.trans_lt e2 h145_245) e))
          (fun e => (ne_of_lt (Eq.trans_lt e1 h136_246) e))))
        (fun e => (ne_of_lt (Eq.trans_lt e1 h136_146) e))))))
    (fun e0 => (split5 c12346
      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_235 (Eq.symm e0)) h026_126) (Eq.symm e)))
      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e0)) h026_126) (Eq.symm e)))
      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e0)) h026_136) (Eq.symm e)))
      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e0)) h026_146) (Eq.symm e)))
      (fun e1 => (split5 c02346
        (fun e => (ne_of_lt (LT.lt.trans_eq h034_235 (Eq.symm e0)) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans_eq h234_235 (Eq.symm e0)) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e0)) h026_036) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e0)) h026_046) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans_eq h046_146 e1) e))))))
    (fun e0 => (split5 c01356
      (fun e1 => (split5 c02346
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h034_035 (Eq.symm e1)) h016_026) (Eq.symm e)))
        (fun e2 => (split5 c12346
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_234 (Eq.symm e2)) h026_126) (Eq.symm e)))
          (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e2) h026_126) (Eq.symm e)))
          (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e2) h026_136) (Eq.symm e)))
          (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e2) h026_146) (Eq.symm e)))
          (fun e3 => (split5 c12356
            (fun e4 => (split5 c01256
              (fun e => (ne_of_lt (LT.lt.trans_eq h025_035 (Eq.symm e1)) (Eq.symm e)))
              (fun e => (unq 0 2 5 6 1 3 (by decide) e e0))
              (fun e5 => (split5 c01246
                (fun e => (ne_of_lt (LT.lt.trans_eq h024_035 (Eq.symm e1)) (Eq.symm e)))
                (fun e6 => (split5 c01346
                  (fun e => (ne_of_lt (LT.lt.trans_eq h034_035 (Eq.symm e1)) (Eq.symm e)))
                  (fun e => (ne_of_lt (Eq.trans_lt e6 h124_134) e))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h134_235 (Eq.symm e0)) (Eq.symm e)))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_234 (Eq.symm e2)) h026_046) (Eq.symm e)))
                  (fun e7 => (split5 c01245
                    (fun e8 => (split5 c01345
                      (fun e => (ne_of_lt (Eq.trans_lt e8 h024_034) e))
                      (fun e => (ne_of_lt (Eq.trans_lt e8 h024_134) e))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e1) e6) h124_134) e))
                      (fun e9 => (split5 c02456
                        (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt e9 h134_234) (Eq.symm e2)) (Eq.symm e)))
                        (fun e => (ne_of_lt (Eq.trans_lt e2 h234_245) e))
                        (fun e => (unq 0 2 5 6 3 4 (by decide) e0 e))
                        (fun e => (unq 0 2 4 6 1 5 (by decide) e6 e))
                        (fun e10 => (split5 c01456
                          (fun e => (ne_of_lt (Eq.trans_lt e1 h035_045) e))
                          (fun e => (ne_of_lt (Eq.trans_lt e1 h035_145) e))
                          (fun e => (unq 0 1 5 6 2 4 (by decide) e5 e))
                          (fun e => (ne_of_lt (LT.lt.trans_eq h145_246 (Eq.symm e10)) (Eq.symm e)))
                          (fun e => (ne_of_lt (LT.lt.trans_eq h146_246 (Eq.symm e10)) (Eq.symm e)))))))
                      (fun e => (unq 0 1 3 4 5 6 (by decide) e e7))))
                    (fun e => (ne_of_lt (LT.lt.trans_eq h015_016 e6) e))
                    (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h025_035 (Eq.symm e1)) e6) e))
                    (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e6) e1) h035_045) (Eq.symm e)))
                    (fun e8 => (split5 c01345
                      (fun e9 => (unq 1 3 4 5 0 2 (by decide) e9 (Eq.trans (Eq.symm e5) e2)))
                      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h015_016 e6) h124_134) e))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e1) e6) h124_134) e))
                      (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq (LT.lt.trans_eq h134_234 (Eq.symm e2)) e5) (Eq.symm e8)) (Eq.symm e)))
                      (fun e => (ne_of_lt (Eq.trans_lt e8 h125_135) e))))))))
                (fun e => (ne_of_lt (LT.lt.trans_eq h124_125 (Eq.symm e5)) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_125 (Eq.symm e5)) h026_046) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (Eq.trans_lt e4 h135_235) (Eq.symm e0)) h036_046) (Eq.symm e)))))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h125_235 (Eq.symm e0)) h036_056) (Eq.symm e)))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (Eq.trans_lt e4 h135_235) (Eq.symm e0)) h036_056) (Eq.symm e)))))
            (fun e => (unq 1 3 5 6 0 2 (by decide) e1 e))
            (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e0) h036_136) (Eq.symm e)))
            (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e0) h036_156) (Eq.symm e)))
            (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e3) h146_156) (Eq.symm e)))))))
        (fun e => (ne_of_lt (LT.lt.trans_eq h234_235 (Eq.symm e0)) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e0)) h036_046) (Eq.symm e)))
        (fun e2 => (split5 c12356
          (fun e3 => (split5 c12346
            (fun e => (ne_of_lt (LT.lt.trans_eq h134_135 (Eq.symm e3)) (Eq.symm e)))
            (fun e4 => (split5 c01256
              (fun e => (ne_of_lt (LT.lt.trans_eq h025_035 (Eq.symm e1)) (Eq.symm e)))
              (fun e => (unq 0 2 5 6 1 3 (by decide) e e0))
              (fun e5 => (split5 c01246
                (fun e => (ne_of_lt (LT.lt.trans_eq h024_035 (Eq.symm e1)) (Eq.symm e)))
                (fun e6 => (split5 c01346
                  (fun e => (ne_of_lt (LT.lt.trans_eq h034_035 (Eq.symm e1)) (Eq.symm e)))
                  (fun e => (ne_of_lt (Eq.trans_lt e6 h124_134) e))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h134_235 (Eq.symm e0)) (Eq.symm e)))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h134_236 (Eq.symm e2)) (Eq.symm e)))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h136_236 (Eq.symm e2)) (Eq.symm e)))))
                (fun e => (ne_of_lt (LT.lt.trans_eq h124_125 (Eq.symm e5)) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans_eq h124_236 (Eq.symm e2)) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans_eq h126_236 (Eq.symm e2)) (Eq.symm e)))))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h125_235 (Eq.symm e0)) h036_056) (Eq.symm e)))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h126_236 (Eq.symm e2)) h046_056) (Eq.symm e)))))
            (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e0)) h036_136) (Eq.symm e)))
            (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e0)) h036_146) (Eq.symm e)))
            (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e2) h046_146) (Eq.symm e)))))
          (fun e => (unq 1 3 5 6 0 2 (by decide) e1 e))
          (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e0) h036_136) (Eq.symm e)))
          (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e0) h036_156) (Eq.symm e)))
          (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e2) h046_156) (Eq.symm e)))))))
      (fun e1 => (split5 c01256
        (fun e => (ne_of_lt (LT.lt.trans_eq h025_135 (Eq.symm e1)) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans_eq h125_135 (Eq.symm e1)) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h125_135 (Eq.symm e1)) h016_026) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h125_135 (Eq.symm e1)) h016_056) (Eq.symm e)))
        (fun e2 => (split5 c01246
          (fun e => (ne_of_lt (LT.lt.trans_eq h024_135 (Eq.symm e1)) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans_eq h124_135 (Eq.symm e1)) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_135 (Eq.symm e1)) h016_026) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_135 (Eq.symm e1)) h016_046) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans_eq h046_056 e2) e))))))
      (fun e => (ne_of_lt (LT.lt.trans_eq h135_235 (Eq.symm e0)) (Eq.symm e)))
      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h135_235 (Eq.symm e0)) h036_056) (Eq.symm e)))
      (fun e1 => (split5 c02346
        (fun e2 => (split5 c01346
          (fun e => (ne_of_lt (LT.lt.trans_eq h016_026 e2) e))
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h016_026 e2) h034_134) e))
          (fun e => (ne_of_lt (LT.lt.trans_eq h134_235 (Eq.symm e0)) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_235 (Eq.symm e0)) h036_046) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans_eq h046_056 e1) e))))
        (fun e2 => (split5 c12346
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_234 (Eq.symm e2)) h026_126) (Eq.symm e)))
          (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e2) h026_126) (Eq.symm e)))
          (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e2) h026_136) (Eq.symm e)))
          (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e2) h026_146) (Eq.symm e)))
          (fun e3 => (split5 c01346
            (fun e4 => (split5 c12356
              (fun e5 => (split5 c01246
                (fun e => (ne_of_lt (LT.lt.trans_eq h024_034 (Eq.symm e4)) (Eq.symm e)))
                (fun e6 => (split5 c02456
                  (fun e7 => (split5 c03456
                    (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e7) h026_036) (Eq.symm e)))
                    (fun e => (ne_of_lt (Eq.trans_lt e0 h235_345) e))
                    (fun e8 => (split5 c01456
                      (fun e => (ne_of_lt (Eq.trans_lt e4 h034_045) e))
                      (fun e => (ne_of_lt (Eq.trans_lt e4 h034_145) e))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h145_345 (Eq.symm e8)) (Eq.symm e)))
                      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h145_345 (Eq.symm e8)) h046_056) (Eq.symm e)))
                      (fun e => (ne_of_lt (Eq.trans_lt e1 h136_146) e))))
                    (fun e => (unq 0 3 4 6 2 5 (by decide) e2 e))
                    (fun e => (ne_of_lt (Eq.trans_lt e1 h136_346) e))))
                  (fun e => (ne_of_lt (Eq.trans_lt e2 h234_245) e))
                  (fun e => (unq 0 2 5 6 3 4 (by decide) e0 e))
                  (fun e => (unq 0 2 4 6 1 5 (by decide) e6 e))
                  (fun e => (ne_of_lt (Eq.trans_lt e1 h136_246) e))))
                (fun e => (ne_of_lt (LT.lt.trans_eq h124_234 (Eq.symm e2)) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_234 (Eq.symm e2)) h026_046) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (Eq.trans_lt e5 h135_235) (Eq.symm e0)) h036_046) (Eq.symm e)))))
              (fun e5 => (split5 c01246
                (fun e => (ne_of_lt (LT.lt.trans_eq h024_034 (Eq.symm e4)) (Eq.symm e)))
                (fun e6 => (unq 0 1 2 3 4 6 (by decide) (Eq.trans (Eq.symm e4) e6) (Eq.trans e0 (Eq.symm e5))))
                (fun e => (ne_of_lt (LT.lt.trans_eq h124_234 (Eq.symm e2)) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_234 (Eq.symm e2)) h026_046) (Eq.symm e)))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e5 (Eq.symm e0)) h036_046) (Eq.symm e)))))
              (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e0) h036_136) (Eq.symm e)))
              (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e0) h036_156) (Eq.symm e)))
              (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e3) h146_156) (Eq.symm e)))))
            (fun e => (unq 0 3 4 6 1 2 (by decide) e e2))
            (fun e => (ne_of_lt (LT.lt.trans_eq h134_235 (Eq.symm e0)) (Eq.symm e)))
            (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_234 (Eq.symm e2)) h026_046) (Eq.symm e)))
            (fun e => (ne_of_lt (LT.lt.trans_eq h046_056 e1) e))))))
        (fun e => (ne_of_lt (LT.lt.trans_eq h234_235 (Eq.symm e0)) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e0)) h036_046) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_056 e1) h136_236) e))))))
    (fun e0 => (split5 c03456
      (fun e1 => (split5 c02456
        (fun e => (ne_of_lt (LT.lt.trans_eq h026_036 e1) e))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h026_036 e1) h045_245) e))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_056 e0) h235_245) e))
        (fun e => (ne_of_lt (Eq.trans_lt e0 h235_245) e))
        (fun e => (ne_of_lt (Eq.trans_lt e0 h235_246) e))))
      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h036_056 e0) h235_345) e))
      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_056 e0) h235_345) e))
      (fun e => (ne_of_lt (Eq.trans_lt e0 h235_345) e))
      (fun e => (ne_of_lt (Eq.trans_lt e0 h235_346) e))))
    (fun e0 => (split5 c01356
      (fun e1 => (split5 c12356
        (fun e2 => (split5 c01256
          (fun e => (ne_of_lt (LT.lt.trans_eq h025_035 (Eq.symm e1)) (Eq.symm e)))
          (fun e3 => (split5 c01246
            (fun e => (ne_of_lt (LT.lt.trans_eq h024_035 (Eq.symm e1)) (Eq.symm e)))
            (fun e => (ne_of_lt (LT.lt.trans_eq h124_125 (Eq.symm e3)) (Eq.symm e)))
            (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_125 (Eq.symm e3)) h016_026) (Eq.symm e)))
            (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_125 (Eq.symm e3)) h016_046) (Eq.symm e)))
            (fun e4 => (split5 c01456
              (fun e => (ne_of_lt (Eq.trans_lt e1 h035_045) e))
              (fun e => (ne_of_lt (Eq.trans_lt e1 h035_145) e))
              (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e4 e2) h135_145) e))
              (fun e5 => (split5 c03456
                (fun e6 => (split5 c02456
                  (fun e => (ne_of_lt (LT.lt.trans_eq h026_036 e6) e))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h026_036 e6) h045_245) e))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e4 e2) h135_245) e))
                  (fun e => (ne_of_lt (Eq.trans_lt e5 h145_245) e))
                  (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h036_056 e5) h145_345) e))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e4 e2) h135_345) e))
                (fun e => (ne_of_lt (Eq.trans_lt e5 h145_345) e))
                (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))
              (fun e5 => (split5 c01245
                (fun e6 => (split5 c01345
                  (fun e => (ne_of_lt (Eq.trans_lt e6 h024_034) e))
                  (fun e => (ne_of_lt (Eq.trans_lt e6 h024_134) e))
                  (fun e => (unq 0 1 4 5 3 6 (by decide) e e5))
                  (fun e7 => (split5 c02345
                    (fun e8 => (split5 c01346
                      (fun e => (ne_of_lt (LT.lt.trans_eq h034_035 (Eq.symm e1)) (Eq.symm e)))
                      (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt e1 h035_045) e7) e))
                      (fun e9 => (split5 c02346
                        (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e8) h025_026) (Eq.symm e)))
                        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h026_036 e9) h134_234) e))
                        (fun e => (ne_of_lt (Eq.trans_lt e9 h134_234) e))
                        (fun e10 => (unq 1 2 4 5 0 3 (by decide) e6 (Eq.trans (Eq.trans (Eq.symm e2) (Eq.symm e4)) e10)))
                        (fun e => (ne_of_lt (Eq.trans_lt e4 h126_236) e))))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e7) h045_046) (Eq.symm e)))
                      (fun e => (ne_of_lt (Eq.trans_lt e4 h126_136) e))))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h025_045 e7) h134_234) e))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h035_045 e7) h134_234) e))
                    (fun e => (ne_of_lt (Eq.trans_lt e7 h134_234) e))
                    (fun e => (ne_of_lt (Eq.trans_lt e7 h134_235) e))))
                  (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h045_046 e4) e2) e))))
                (fun e6 => (split5 c03456
                  (fun e7 => (split5 c02456
                    (fun e => (ne_of_lt (LT.lt.trans_eq h026_036 e7) e))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h026_036 e7) h045_245) e))
                    (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e4 e2) h135_245) e))
                    (fun e8 => (unq 3 4 5 6 0 2 (by decide) e7 (Eq.trans (Eq.symm e0) e8)))
                    (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (LT.lt.trans_eq h036_046 e4) e2) h135_345) e))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e4 e2) h135_345) e))
                  (fun e7 => (unq 1 3 5 6 0 4 (by decide) e1 (Eq.trans (Eq.symm e5) e7)))
                  (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))
                (fun e => (unq 0 1 4 5 2 6 (by decide) e e5))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (LT.lt.trans_eq h124_125 (Eq.symm e3)) e1) h035_045) (Eq.symm e)))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e3) e1) h035_045) (Eq.symm e)))))))))
          (fun e3 => (split5 c01456
            (fun e => (ne_of_lt (Eq.trans_lt e1 h035_045) e))
            (fun e => (ne_of_lt (Eq.trans_lt e1 h035_145) e))
            (fun e => (unq 0 1 5 6 2 4 (by decide) e3 e))
            (fun e4 => (split5 c03456
              (fun e5 => (split5 c02456
                (fun e => (ne_of_lt (LT.lt.trans_eq h026_036 e5) e))
                (fun e => (ne_of_lt (Eq.trans_lt e3 h125_245) e))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_056 e4) h145_245) e))
                (fun e => (ne_of_lt (Eq.trans_lt e4 h145_245) e))
                (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h036_056 e4) h145_345) e))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_056 e4) h145_345) e))
              (fun e => (ne_of_lt (Eq.trans_lt e4 h145_345) e))
              (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))
            (fun e4 => (split5 c01246
              (fun e => (ne_of_lt (LT.lt.trans_eq h024_035 (Eq.symm e1)) (Eq.symm e)))
              (fun e5 => (split5 c01245
                (fun e6 => (split5 c02346
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h034_035 (Eq.symm e1)) h016_026) (Eq.symm e)))
                  (fun e7 => (split5 c01346
                    (fun e => (ne_of_lt (LT.lt.trans_eq h034_035 (Eq.symm e1)) (Eq.symm e)))
                    (fun e => (ne_of_lt (Eq.trans_lt e5 h124_134) e))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_234 (Eq.symm e7)) h026_036) (Eq.symm e)))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_234 (Eq.symm e7)) h026_046) (Eq.symm e)))
                    (fun e8 => (split5 c01345
                      (fun e => (ne_of_lt (Eq.trans_lt e6 h024_034) e))
                      (fun e => (ne_of_lt (Eq.trans_lt e6 h024_134) e))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e1) e5) h124_134) e))
                      (fun e9 => (split5 c02456
                        (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt e9 h134_234) (Eq.symm e7)) (Eq.symm e)))
                        (fun e => (ne_of_lt (Eq.trans_lt e3 h125_245) e))
                        (fun e10 => (split5 c03456
                          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (Eq.trans_lt e9 h134_234) (Eq.symm e7)) h026_036) (Eq.symm e)))
                          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h036_046 e10) h245_345) e))
                          (fun e => (ne_of_lt (Eq.trans_lt e10 h245_345) e))
                          (fun e => (unq 0 3 4 6 2 5 (by decide) e7 e))
                          (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))
                        (fun e => (unq 0 2 4 6 1 5 (by decide) e5 e))
                        (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
                      (fun e => (unq 0 1 3 4 5 6 (by decide) e e8))))))
                  (fun e => (unq 0 2 4 6 1 3 (by decide) e5 e))
                  (fun e7 => (split5 c02456
                    (fun e8 => (split5 c03456
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e8) h026_036) (Eq.symm e)))
                      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h036_046 e7) h234_345) e))
                      (fun e => (ne_of_lt (Eq.trans_lt e7 h234_345) e))
                      (fun e9 => (unq 1 3 5 6 0 4 (by decide) e1 (Eq.trans (Eq.symm e4) e9)))
                      (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))
                    (fun e => (ne_of_lt (Eq.trans_lt e3 h125_245) e))
                    (fun e => (ne_of_lt (Eq.trans_lt e7 h234_245) e))
                    (fun e => (unq 0 2 4 6 1 5 (by decide) e5 e))
                    (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h046_056 e0) e))))
                (fun e => (ne_of_lt (LT.lt.trans_eq h015_016 e5) e))
                (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h025_035 (Eq.symm e1)) e5) e))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e5) e1) h035_045) (Eq.symm e)))
                (fun e6 => (split5 c02345
                  (fun e7 => (split5 c01345
                    (fun e => (ne_of_lt (LT.lt.trans_eq h015_025 e7) e))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h015_016 e5) h124_134) e))
                    (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e1) e5) h124_134) e))
                    (fun e8 => (unq 2 3 4 5 0 1 (by decide) e7 (Eq.trans (Eq.symm e6) e8)))
                    (fun e => (ne_of_lt (Eq.trans_lt e6 h125_135) e))))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (LT.lt.trans_eq h025_035 (Eq.symm e1)) e5) h124_234) e))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e1) e5) h124_234) e))
                  (fun e => (unq 0 2 3 5 4 6 (by decide) e e0))
                  (fun e => (ne_of_lt (Eq.trans_lt e6 h125_235) e))))))
              (fun e => (ne_of_lt (LT.lt.trans_eq h124_125 (Eq.symm e3)) (Eq.symm e)))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_125 (Eq.symm e3)) h026_046) (Eq.symm e)))
              (fun e5 => (split5 c03456
                (fun e6 => (split5 c02456
                  (fun e => (ne_of_lt (LT.lt.trans_eq h026_036 e6) e))
                  (fun e => (ne_of_lt (Eq.trans_lt e3 h125_245) e))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e5 e2) h135_245) e))
                  (fun e7 => (unq 3 4 5 6 0 2 (by decide) e6 (Eq.trans (Eq.symm e0) e7)))
                  (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (LT.lt.trans_eq h036_046 e5) e2) h135_345) e))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e5 e2) h135_345) e))
                (fun e6 => (unq 1 3 5 6 0 4 (by decide) e1 (Eq.trans (Eq.symm e4) e6)))
                (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))))))
          (fun e => (ne_of_lt (LT.lt.trans_eq h125_236 (Eq.symm e0)) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans_eq h126_236 (Eq.symm e0)) (Eq.symm e)))))
        (fun e => (unq 1 3 5 6 0 2 (by decide) e1 e))
        (fun e2 => (split5 c01256
          (fun e => (ne_of_lt (LT.lt.trans_eq h025_035 (Eq.symm e1)) (Eq.symm e)))
          (fun e3 => (split5 c01246
            (fun e => (ne_of_lt (LT.lt.trans_eq h024_035 (Eq.symm e1)) (Eq.symm e)))
            (fun e => (ne_of_lt (LT.lt.trans_eq h124_125 (Eq.symm e3)) (Eq.symm e)))
            (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_125 (Eq.symm e3)) h016_026) (Eq.symm e)))
            (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_125 (Eq.symm e3)) h016_046) (Eq.symm e)))
            (fun e4 => (split5 c03456
              (fun e5 => (split5 c02456
                (fun e => (ne_of_lt (LT.lt.trans_eq h026_036 e5) e))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h026_036 e5) h045_245) e))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (Eq.trans_lt e4 h126_136) e2) h235_245) e))
                (fun e6 => (unq 3 4 5 6 0 2 (by decide) e5 (Eq.trans (Eq.symm e0) e6)))
                (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h036_136 e2) h235_345) e))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (Eq.trans_lt e4 h126_136) e2) h235_345) e))
              (fun e5 => (split5 c02456
                (fun e6 => (unq 2 4 5 6 0 3 (by decide) e6 (Eq.trans (Eq.symm e0) e5)))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h026_136 e2) h235_245) e))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (Eq.trans_lt e4 h126_136) e2) h235_245) e))
                (fun e => (ne_of_lt (LT.lt.trans_eq h245_345 (Eq.symm e5)) (Eq.symm e)))
                (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
              (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))))
          (fun e3 => (split5 c01456
            (fun e => (ne_of_lt (Eq.trans_lt e1 h035_045) e))
            (fun e => (ne_of_lt (Eq.trans_lt e1 h035_145) e))
            (fun e => (unq 0 1 5 6 2 4 (by decide) e3 e))
            (fun e4 => (split5 c03456
              (fun e5 => (split5 c02456
                (fun e => (ne_of_lt (LT.lt.trans_eq h026_036 e5) e))
                (fun e => (ne_of_lt (Eq.trans_lt e3 h125_245) e))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_056 e4) h145_245) e))
                (fun e => (ne_of_lt (Eq.trans_lt e4 h145_245) e))
                (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h036_056 e4) h145_345) e))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_056 e4) h145_345) e))
              (fun e => (ne_of_lt (Eq.trans_lt e4 h145_345) e))
              (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))
            (fun e4 => (split5 c01246
              (fun e => (ne_of_lt (LT.lt.trans_eq h024_035 (Eq.symm e1)) (Eq.symm e)))
              (fun e5 => (split5 c01245
                (fun e6 => (split5 c02346
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h034_035 (Eq.symm e1)) h016_026) (Eq.symm e)))
                  (fun e7 => (split5 c01346
                    (fun e => (ne_of_lt (LT.lt.trans_eq h034_035 (Eq.symm e1)) (Eq.symm e)))
                    (fun e => (ne_of_lt (Eq.trans_lt e5 h124_134) e))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_234 (Eq.symm e7)) h026_036) (Eq.symm e)))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_234 (Eq.symm e7)) h026_046) (Eq.symm e)))
                    (fun e8 => (split5 c03456
                      (fun e9 => (split5 c02456
                        (fun e => (ne_of_lt (LT.lt.trans_eq h026_036 e9) e))
                        (fun e => (ne_of_lt (Eq.trans_lt e3 h125_245) e))
                        (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e8 e2) h235_245) e))
                        (fun e => (unq 0 2 4 6 1 5 (by decide) e5 e))
                        (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
                      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h036_136 e2) h235_345) e))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e8 e2) h235_345) e))
                      (fun e => (unq 0 3 4 6 2 5 (by decide) e7 e))
                      (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))))
                  (fun e => (unq 0 2 4 6 1 3 (by decide) e5 e))
                  (fun e7 => (split5 c02456
                    (fun e8 => (split5 c03456
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e8) h026_036) (Eq.symm e)))
                      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h036_046 e7) h234_345) e))
                      (fun e => (ne_of_lt (Eq.trans_lt e7 h234_345) e))
                      (fun e9 => (unq 1 3 5 6 0 4 (by decide) e1 (Eq.trans (Eq.symm e4) e9)))
                      (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))
                    (fun e => (ne_of_lt (Eq.trans_lt e3 h125_245) e))
                    (fun e => (ne_of_lt (Eq.trans_lt e7 h234_245) e))
                    (fun e => (unq 0 2 4 6 1 5 (by decide) e5 e))
                    (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h046_056 e0) e))))
                (fun e => (ne_of_lt (LT.lt.trans_eq h015_016 e5) e))
                (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h025_035 (Eq.symm e1)) e5) e))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e5) e1) h035_045) (Eq.symm e)))
                (fun e6 => (split5 c02345
                  (fun e7 => (split5 c01345
                    (fun e => (ne_of_lt (LT.lt.trans_eq h015_025 e7) e))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h015_016 e5) h124_134) e))
                    (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e1) e5) h124_134) e))
                    (fun e8 => (unq 2 3 4 5 0 1 (by decide) e7 (Eq.trans (Eq.symm e6) e8)))
                    (fun e => (ne_of_lt (Eq.trans_lt e6 h125_135) e))))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (LT.lt.trans_eq h025_035 (Eq.symm e1)) e5) h124_234) e))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e1) e5) h124_234) e))
                  (fun e => (unq 0 2 3 5 4 6 (by decide) e e0))
                  (fun e => (ne_of_lt (Eq.trans_lt e6 h125_235) e))))))
              (fun e => (ne_of_lt (LT.lt.trans_eq h124_125 (Eq.symm e3)) (Eq.symm e)))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_125 (Eq.symm e3)) h026_046) (Eq.symm e)))
              (fun e5 => (split5 c03456
                (fun e6 => (split5 c02456
                  (fun e => (ne_of_lt (LT.lt.trans_eq h026_036 e6) e))
                  (fun e => (ne_of_lt (Eq.trans_lt e3 h125_245) e))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (Eq.trans_lt e5 h126_136) e2) h235_245) e))
                  (fun e7 => (unq 1 2 5 6 3 4 (by decide) e2 (Eq.trans (Eq.symm e4) e7)))
                  (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h036_136 e2) h235_345) e))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (Eq.trans_lt e5 h126_136) e2) h235_345) e))
                (fun e6 => (unq 1 3 5 6 0 4 (by decide) e1 (Eq.trans (Eq.symm e4) e6)))
                (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))))))
          (fun e => (ne_of_lt (LT.lt.trans_eq h125_236 (Eq.symm e0)) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans_eq h126_236 (Eq.symm e0)) (Eq.symm e)))))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h235_236 (Eq.symm e0)) h056_156) (Eq.symm e)))
        (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e0) h056_156) (Eq.symm e)))))
      (fun e1 => (split5 c01256
        (fun e => (ne_of_lt (LT.lt.trans_eq h025_135 (Eq.symm e1)) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans_eq h125_135 (Eq.symm e1)) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h125_135 (Eq.symm e1)) h016_026) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans_eq h125_236 (Eq.symm e0)) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans_eq h126_236 (Eq.symm e0)) (Eq.symm e)))))
      (fun e1 => (split5 c01256
        (fun e2 => (split5 c12356
          (fun e3 => (split5 c01456
            (fun e => (ne_of_lt (Eq.trans_lt e2 h025_045) e))
            (fun e => (ne_of_lt (Eq.trans_lt e2 h025_145) e))
            (fun e => (unq 0 1 5 6 3 4 (by decide) e1 e))
            (fun e4 => (split5 c03456
              (fun e5 => (split5 c02456
                (fun e => (ne_of_lt (LT.lt.trans_eq h026_036 e5) e))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h026_036 e1) h135_245) e))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_056 e4) h145_245) e))
                (fun e => (ne_of_lt (Eq.trans_lt e4 h145_245) e))
                (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
              (fun e => (ne_of_lt (Eq.trans_lt e1 h135_345) e))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_056 e4) h145_345) e))
              (fun e => (ne_of_lt (Eq.trans_lt e4 h145_345) e))
              (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))
            (fun e4 => (split5 c12456
              (fun e => (ne_of_lt (Eq.trans_lt e3 h135_145) e))
              (fun e => (ne_of_lt (Eq.trans_lt e3 h135_245) e))
              (fun e => (unq 1 2 5 6 0 4 (by decide) e2 e))
              (fun e5 => (split5 c03456
                (fun e6 => (split5 c02456
                  (fun e => (ne_of_lt (LT.lt.trans_eq h026_036 e6) e))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h026_156 e5) e))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h046_156 e5) e))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h056_156 e5) e))
                  (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
                (fun e => (ne_of_lt (Eq.trans_lt e1 h135_345) e))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_156 e5) h245_345) e))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h056_156 e5) h245_345) e))
                (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))
              (fun e5 => (split5 c01246
                (fun e => (ne_of_lt (LT.lt.trans_eq h024_025 (Eq.symm e2)) (Eq.symm e)))
                (fun e6 => (unq 0 1 4 5 2 6 (by decide) (Eq.trans (Eq.symm e2) e6) e4))
                (fun e6 => (split5 c01245
                  (fun e => (unq 1 2 4 5 0 6 (by decide) e e5))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h015_026 e6) e))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h025_026 e6) e))
                  (fun e7 => (split5 c02345
                    (fun e8 => (split5 c01345
                      (fun e => (ne_of_lt (LT.lt.trans_eq h015_025 e8) e))
                      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h015_025 e8) h034_134) e))
                      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h035_045 e7) h124_134) e))
                      (fun e => (ne_of_lt (Eq.trans_lt e7 h124_134) e))
                      (fun e => (ne_of_lt (Eq.trans_lt e7 h124_135) e))))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h025_026 e6) h124_234) e))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h035_045 e7) h124_234) e))
                    (fun e => (ne_of_lt (Eq.trans_lt e7 h124_234) e))
                    (fun e => (ne_of_lt (Eq.trans_lt e7 h124_235) e))))
                  (fun e7 => (split5 c03456
                    (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt e7 h125_135) (Eq.symm e1)) (Eq.symm e)))
                    (fun e => (ne_of_lt (Eq.trans_lt e1 h135_345) e))
                    (fun e8 => (split5 c02456
                      (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt e6 h124_125) (Eq.symm e7)) e))
                      (fun e => (ne_of_lt (Eq.trans_lt e6 h124_245) e))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h245_345 (Eq.symm e8)) (Eq.symm e)))
                      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h245_345 (Eq.symm e8)) h046_056) (Eq.symm e)))
                      (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
                    (fun e8 => (split5 c02456
                      (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt e6 h124_125) (Eq.symm e7)) e))
                      (fun e => (ne_of_lt (Eq.trans_lt e6 h124_245) e))
                      (fun e9 => (split5 c02346
                        (fun e10 => (unq 0 1 2 3 4 6 (by decide) (Eq.trans (Eq.symm e10) e6) (Eq.trans e1 (Eq.symm e3))))
                        (fun e => (ne_of_lt (Eq.trans_lt e6 h124_234) e))
                        (fun e10 => (unq 1 2 4 5 3 6 (by decide) (Eq.trans (Eq.symm e1) e10) e5))
                        (fun e => (ne_of_lt (LT.lt.trans_eq h234_245 (Eq.symm e9)) (Eq.symm e)))
                        (fun e => (ne_of_lt (LT.lt.trans_eq h046_056 e0) e))))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h245_345 (Eq.symm e8)) (Eq.symm e)))
                      (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
                    (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_135 (Eq.symm e1)) h036_046) (Eq.symm e)))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e3 (Eq.symm e1)) h036_046) (Eq.symm e)))))))))
          (fun e3 => (split5 c12346
            (fun e => (ne_of_lt (LT.lt.trans_eq h134_235 (Eq.symm e3)) (Eq.symm e)))
            (fun e => (ne_of_lt (LT.lt.trans_eq h234_235 (Eq.symm e3)) (Eq.symm e)))
            (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e3)) h126_136) (Eq.symm e)))
            (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e3)) h126_146) (Eq.symm e)))
            (fun e4 => (split5 c03456
              (fun e5 => (split5 c02456
                (fun e => (ne_of_lt (LT.lt.trans_eq h026_036 e5) e))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h026_036 e1) h135_245) e))
                (fun e6 => (split5 c12456
                  (fun e7 => (unq 1 2 3 4 5 6 (by decide) (Eq.trans (Eq.symm e7) e3) e4))
                  (fun e => (ne_of_lt (Eq.trans_lt e3 h235_245) e))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e6) h046_146) (Eq.symm e)))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e6) h046_156) (Eq.symm e)))
                  (fun e7 => (split5 c01245
                    (fun e => (unq 1 2 4 5 0 6 (by decide) e e7))
                    (fun e8 => (split5 c01246
                      (fun e => (ne_of_lt (LT.lt.trans_eq h024_025 (Eq.symm e2)) (Eq.symm e)))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e8) h015_016) (Eq.symm e)))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e8) h015_026) (Eq.symm e)))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e8) h015_046) (Eq.symm e)))
                      (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt e3 h235_245) (Eq.symm e6)) (Eq.symm e)))))
                    (fun e8 => (unq 0 1 4 5 2 6 (by decide) e8 (Eq.trans e0 (Eq.symm e4))))
                    (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h124_135 (Eq.symm e1)) e5) (Eq.symm e)))
                    (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h125_135 (Eq.symm e1)) e5) (Eq.symm e)))))))
                (fun e6 => (unq 1 2 5 6 0 4 (by decide) e2 (Eq.trans (Eq.trans e4 (Eq.symm e0)) e6)))
                (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
              (fun e => (ne_of_lt (Eq.trans_lt e1 h135_345) e))
              (fun e5 => (split5 c23456
                (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans (LT.lt.trans_eq h245_345 (Eq.symm e5)) h046_056) e0) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt (Eq.symm e5) h046_056) e0) (Eq.symm e)))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e5) h046_246) (Eq.symm e)))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e5) h046_256) (Eq.symm e)))
                (fun e6 => (split5 c02456
                  (fun e7 => (split5 c12456
                    (fun e => (unq 2 4 5 6 0 1 (by decide) e7 e))
                    (fun e => (ne_of_lt (Eq.trans_lt e3 h235_245) e))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h245_345 (Eq.symm e5)) h046_146) (Eq.symm e)))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h245_345 (Eq.symm e5)) h046_156) (Eq.symm e)))
                    (fun e8 => (split5 c12345
                      (fun e => (unq 2 3 4 5 1 6 (by decide) e e6))
                      (fun e9 => (split5 c02346
                        (fun e => (ne_of_lt (LT.lt.trans_eq h034_045 (Eq.symm e7)) (Eq.symm e)))
                        (fun e10 => (unq 0 1 5 6 2 3 (by decide) (Eq.trans e10 (Eq.symm e9)) e1))
                        (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt (Eq.symm e9) h125_135) (Eq.symm e1)) (Eq.symm e)))
                        (fun e => (ne_of_lt (LT.lt.trans_eq h234_345 (Eq.symm e5)) (Eq.symm e)))
                        (fun e => (ne_of_lt (LT.lt.trans_eq h046_056 e0) e))))
                      (fun e => (unq 1 2 4 5 3 6 (by decide) e e8))
                      (fun e9 => (split5 c02346
                        (fun e => (ne_of_lt (LT.lt.trans_eq h034_045 (Eq.symm e7)) (Eq.symm e)))
                        (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt e7 h045_145) e9) e))
                        (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt e1 h135_145) e9) e))
                        (fun e => (ne_of_lt (LT.lt.trans_eq h234_345 (Eq.symm e5)) (Eq.symm e)))
                        (fun e => (ne_of_lt (LT.lt.trans_eq h046_056 e0) e))))
                      (fun e => (unq 2 4 5 6 0 1 (by decide) e7 (Eq.trans e3 (Eq.symm e))))))))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h026_036 e1) h135_245) e))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h245_345 (Eq.symm e5)) (Eq.symm e)))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h245_345 (Eq.symm e5)) h046_056) (Eq.symm e)))
                  (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))))
              (fun e5 => (unq 1 3 5 6 2 4 (by decide) e3 (Eq.trans (Eq.trans e4 (Eq.symm e0)) e5)))
              (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))))
          (fun e => (unq 1 2 5 6 0 3 (by decide) e2 e))
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h235_236 (Eq.symm e0)) h056_156) (Eq.symm e)))
          (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e0) h056_156) (Eq.symm e)))))
        (fun e2 => (split5 c01246
          (fun e => (ne_of_lt (LT.lt.trans_eq h024_125 (Eq.symm e2)) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans_eq h124_125 (Eq.symm e2)) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_125 (Eq.symm e2)) h016_026) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_125 (Eq.symm e2)) h016_046) (Eq.symm e)))
          (fun e3 => (split5 c12356
            (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt (Eq.symm e1) h036_046) e3) (Eq.symm e)))
            (fun e4 => (split5 c12346
              (fun e => (ne_of_lt (LT.lt.trans_eq h134_235 (Eq.symm e4)) (Eq.symm e)))
              (fun e => (ne_of_lt (LT.lt.trans_eq h234_235 (Eq.symm e4)) (Eq.symm e)))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e4)) h126_136) (Eq.symm e)))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e4)) h126_146) (Eq.symm e)))
              (fun e5 => (split5 c03456
                (fun e6 => (split5 c02456
                  (fun e => (ne_of_lt (LT.lt.trans_eq h026_036 e6) e))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h026_036 e1) h135_245) e))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e3 e4) h235_245) e))
                  (fun e7 => (unq 3 4 5 6 0 2 (by decide) e6 (Eq.trans (Eq.symm e0) e7)))
                  (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
                (fun e => (ne_of_lt (Eq.trans_lt e1 h135_345) e))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e3 e4) h235_345) e))
                (fun e6 => (unq 1 3 5 6 2 4 (by decide) e4 (Eq.trans (Eq.trans e5 (Eq.symm e0)) e6)))
                (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))))
            (fun e4 => (split5 c12346
              (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans (LT.lt.trans_eq h134_135 (Eq.symm e1)) h036_046) e3) (Eq.symm e)))
              (fun e5 => (split5 c02345
                (fun e6 => (split5 c01346
                  (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt (Eq.symm e6) h025_125) (Eq.symm e2)) (Eq.symm e)))
                  (fun e7 => (unq 2 3 4 5 0 1 (by decide) e6 (Eq.trans (Eq.symm e2) e7)))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h134_135 (Eq.symm e1)) (Eq.symm e)))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_135 (Eq.symm e1)) h036_046) (Eq.symm e)))
                  (fun e => (ne_of_lt (Eq.trans_lt e3 h126_136) e))))
                (fun e => (ne_of_lt (LT.lt.trans_eq h025_126 e5) e))
                (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h035_046 e3) e5) e))
                (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h045_046 e3) e5) e))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (LT.lt.trans_eq h045_046 e3) e5) h234_235) e))))
              (fun e => (ne_of_lt (LT.lt.trans_eq h234_235 (Eq.symm e4)) (Eq.symm e)))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e4)) h136_146) (Eq.symm e)))
              (fun e5 => (split5 c03456
                (fun e6 => (split5 c02456
                  (fun e => (ne_of_lt (LT.lt.trans_eq h026_036 e6) e))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h026_036 e1) h135_245) e))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (Eq.trans_lt e3 h126_136) e4) h235_245) e))
                  (fun e7 => (unq 1 2 5 6 3 4 (by decide) e4 (Eq.trans (Eq.trans e5 (Eq.symm e0)) e7)))
                  (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
                (fun e => (ne_of_lt (Eq.trans_lt e1 h135_345) e))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (Eq.trans_lt e3 h126_136) e4) h235_345) e))
                (fun e6 => (split5 c02456
                  (fun e7 => (unq 2 4 5 6 0 3 (by decide) e7 (Eq.trans (Eq.symm e0) e6)))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h026_036 e1) h135_245) e))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (Eq.trans_lt e3 h126_136) e4) h235_245) e))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h245_345 (Eq.symm e6)) (Eq.symm e)))
                  (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
                (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))))
            (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h235_236 (Eq.symm e0)) h056_156) (Eq.symm e)))
            (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e0) h056_156) (Eq.symm e)))))))
        (fun e => (unq 0 1 5 6 2 3 (by decide) e e1))
        (fun e => (ne_of_lt (LT.lt.trans_eq h125_236 (Eq.symm e0)) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans_eq h126_236 (Eq.symm e0)) (Eq.symm e)))))
      (fun e => (ne_of_lt (LT.lt.trans_eq h135_236 (Eq.symm e0)) (Eq.symm e)))
      (fun e => (ne_of_lt (LT.lt.trans_eq h136_236 (Eq.symm e0)) (Eq.symm e))))))
end OrderedSeven

namespace HyperbolaEight
noncomputable def score (x y z : ℝ) : ℝ :=
  (1 + x*y) * (1 + y*z) * (1 + z*x) / (x*y*z)

lemma rotate (x y z : ℝ) : score x y z = score y z x := by
  unfold score
  congr 1 <;> ring

noncomputable def gap (x h k : ℝ) : ℝ := (x-h)^2 + (x⁻¹-k)^2

set_option maxHeartbeats 1000000 in
lemma model {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    4 * gap a ((a+b+c+(a*b*c)⁻¹)/2) ((a⁻¹+b⁻¹+c⁻¹+a*b*c)/2) =
    score (a^2) (b^2) (c^2) := by
  unfold gap score
  field_simp
  ring

lemma chord {a b h k u v : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (ab : a ≠ b)
    (p : gap a h k = gap b h k) (q : gap a u v = gap b u v) :
    (h-u)*a*b = k-v := by
  have t : (a-b)*((h-u)*a*b-(k-v)) = 0 := by
    calc _ = -(a*b)/2 * ((gap a h k - gap b h k) - (gap a u v - gap b u v)) := by
              unfold gap
              field_simp
              ring
         _ = 0 := by rw [p,q]; ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_left (sub_ne_zero.mpr ab))

lemma radius {a b c h k R : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ea : gap a h k = R) (eb : gap b h k = R) (ec : gap c h k = R) :
    4*R = score (a^2) (b^2) (c^2) := by
  let u := (a+b+c+(a*b*c)⁻¹)/2
  let v := (a⁻¹+b⁻¹+c⁻¹+a*b*c)/2
  have A : 4 * gap a u v = score (a^2) (b^2) (c^2) := model ha hb hc
  have B := model hb hc ha
  have C := model hc ha hb
  rw [show (b+c+a+(b*c*a)⁻¹)/2 = u from by unfold u; ring,
      show (b⁻¹+c⁻¹+a⁻¹+b*c*a)/2 = v from by unfold v; ring,
      ← rotate (a^2) (b^2) (c^2)] at B
  rw [show (c+a+b+(c*a*b)⁻¹)/2 = u from by unfold u; ring,
      show (c⁻¹+a⁻¹+b⁻¹+c*a*b)/2 = v from by unfold v; ring,
      rotate (c^2) (a^2) (b^2)] at C
  have d := chord (h:=h) (k:=k) (u:=u) (v:=v) ha hb ab (ea.trans eb.symm) (by linarith)
  have e := chord (h:=h) (k:=k) (u:=u) (v:=v) ha hc ac (ea.trans ec.symm) (by linarith)
  have hu : h = u := by
    have : (h-u)*(a*(b-c)) = 0 := by linear_combination d - e
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (mul_ne_zero ha (sub_ne_zero.mpr bc)))
  have kv : k = v := by rw [hu] at d; linarith
  rw [← ea,hu,kv,A]
end HyperbolaEight

/- Two different apex parameters cannot balance the same two disjoint pairs. -/
namespace HyperbolaEight

set_option maxHeartbeats 800000 in
lemma difference {x y z w a b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hw : 0 < w) (ha : 0 < a) (hb : 0 < b) :
    score x y a - score z w a - (score x y b - score z w b) =
    (a-b)*(x*y-z*w)*(1+1/(a*b*x*y*z*w)) := by
  unfold score
  field_simp
  ring

lemma balance {x y z w a b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hw : 0 < w) (ha : 0 < a) (hb : 0 < b)
    (xz : x < z) (xw : x < w) (ab : a ≠ b)
    (ea : score x y a = score z w a) (eb : score x y b = score z w b) : False := by
  have prod : x*y = z*w := by
    have d := difference hx hy hz hw ha hb
    rw [ea,eb,sub_self,sub_self,sub_self] at d
    have h : 0 < 1+1/(a*b*x*y*z*w) := by positivity
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp d.symm).resolve_right h.ne')).resolve_left
      (sub_ne_zero.mpr ab))
  have e : (1+y*a)*(1+a*x) = (1+w*a)*(1+a*z) := by
    unfold score at ea
    rw [prod,mul_assoc (1+z*w),mul_assoc (1+z*w)] at ea
    exact mul_left_cancel₀ (show 1+z*w ≠ 0 by positivity)
      ((div_left_inj' (show z*w*a ≠ 0 by positivity)).mp ea)
  have sum : x+y = z+w := by
    apply mul_right_cancel₀ ha.ne'
    linear_combination e - a^2 * prod
  have t : (z-x)*(w-x) = 0 := by linear_combination x * sum - prod
  exact (mul_pos (sub_pos.mpr xz) (sub_pos.mpr xw)).ne' t

end HyperbolaEight

open Finset EuclideanGeometry Erdos827
open scoped Classical
namespace HyperbolaEight

lemma step4 {x u y z : ℝ} (xp : 0 < x) (yp : 0 < y) (zp : 0 < z) (hu : x < u)
    (h : 1 < x*u*y*z) : score x y z < score u y z := by
  have up : 0 < u := xp.trans hu
  have D : score u y z - score x y z =
      (u-x)*(1+y*z)*(x*u*y*z-1)/(x*u*y*z) := by
    unfold score
    field_simp
    ring
  apply sub_pos.mp
  rw [D]
  exact div_pos (mul_pos (mul_pos (sub_pos.mpr hu) (by positivity)) (sub_pos.mpr h)) (by positivity)




end HyperbolaEight

/- Lifting the seven-parameter certificate to a plane configuration. -/
open Finset EuclideanGeometry Erdos827
open scoped Classical
namespace HyperbolaEight

set_option maxHeartbeats 1500000 in
lemma of_ordered7 {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    (p : ℕ → ℝ²) (sel : ∀ i < 7, p i ∈ X)
    (inj : ∀ i j, i < j → j < 7 → p i ≠ p j)
    (f : ℕ → ℕ → ℕ → ℝ) (mono : OrderedSeven.Increasing f) (unq : OrderedSeven.Unique f) (val : ℝ → ℝ)
    (spec : ∀ i j k, i < j → j < k → k < 7 → ∀ r,
      OnCircleOfRadius {p i,p j,p k} r → f i j k = val r) :
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y := by
  obtain ⟨a,b,c,d,e,hab,hgood⟩ := OrderedSeven.seven f mono unq
  obtain ⟨col,track,-⟩ := Erdos827RefinedGeo.radius_coloring X gp
  let Y : Finset ℝ² := {p a,p b,p c,p d,p e}
  have yx : Y ⊆ X := by
    intro x hx
    simp only [Y, mem_insert, mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> apply sel <;> omega
  have y5 : Y.card = 5 := by
    have hab0 := inj a b (by omega) (by omega)
    have hac0 := inj a c (by omega) (by omega)
    have had0 := inj a d (by omega) (by omega)
    have hae0 := inj a e (by omega) (by omega)
    have hbc0 := inj b c (by omega) (by omega)
    have hbd0 := inj b d (by omega) (by omega)
    have hbe0 := inj b e (by omega) (by omega)
    have hcd0 := inj c d (by omega) (by omega)
    have hce0 := inj c e (by omega) (by omega)
    have hde0 := inj d e (by omega) (by omega)
    simp [Y, hab0,hac0,had0,hae0,hbc0,hbd0,hbe0,hcd0,hce0,hde0]
  let g : Finset ℝ² → ℝ := fun T => val (col T)
  have member (i j k : ℕ) (h : i < j ∧ j < k ∧ k < 7 ∧ p i ∈ Y ∧ p j ∈ Y ∧ p k ∈ Y) :
      f i j k ∈ (Y.powersetCard 3).image g := by
    have sub : ({p i,p j,p k} : Finset ℝ²) ⊆ Y := by
      exact insert_subset h.2.2.2.1 (insert_subset h.2.2.2.2.1 (singleton_subset_iff.mpr h.2.2.2.2.2))
    have sz : ({p i,p j,p k} : Finset ℝ²).card = 3 :=
      card_eq_three.mpr ⟨_,_,_,inj i j (by omega) (by omega),inj i k (by omega) (by omega),
        inj j k (by omega) (by omega),rfl⟩
    refine mem_image.mpr ⟨_,mem_powersetCard.mpr ⟨sub,sz⟩,?_⟩
    exact (spec i j k h.1 h.2.1 h.2.2.1 _ ((track _ (sub.trans yx) sz _).mp rfl)).symm
  have sub : (OrderedSeven.Labels f a b c d e).toFinset ⊆ (Y.powersetCard 3).image g := by
    intro u hu
    simp only [List.mem_toFinset, OrderedSeven.Labels, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact member a b c (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
    · exact member a b d (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
    · exact member a b e (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
    · exact member a c d (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
    · exact member a c e (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
    · exact member a d e (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
    · exact member b c d (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
    · exact member b c e (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
    · exact member b d e (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
    · exact member c d e (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
  have size := card_le_card sub
  rw [List.toFinset_card_of_nodup hgood] at size
  have ninj : Set.InjOn g (Y.powersetCard 3 : Set (Finset ℝ²)) := by
    apply card_image_iff.mp
    apply le_antisymm card_image_le
    rw [card_powersetCard, y5]
    exact size
  refine ⟨Y,yx,y5,?_⟩
  intro T ty U uy t3 u3 diff r hr hs
  apply diff
  exact ninj (mem_powersetCard.mpr ⟨ty,t3⟩) (mem_powersetCard.mpr ⟨uy,u3⟩)
    (congrArg val (((track T (ty.trans yx) t3 r).mpr hr).trans
      ((track U (uy.trans yx) u3 r).mpr hs).symm))

end HyperbolaEight

namespace HyperbolaEight

lemma placed7 (q : ℕ → ℝ) (i j a : ℕ) :
    OrderedSeven.placed (fun i j k => score (q i) (q j) (q k)) i j a =
      score (q i) (q j) (q a) := by
  unfold OrderedSeven.placed
  split_ifs
  · exact rotate _ _ _
  · change score (q i) (q a) (q j) = score (q i) (q j) (q a)
    unfold score
    congr 1 <;> ring
  · rfl

lemma unique7 (q : ℕ → ℝ) (hp : ∀ i < 7, 0 < q i)
    (lt : ∀ i j, i < j → j < 7 → q i < q j) :
    OrderedSeven.Unique (fun i j k => score (q i) (q j) (q k)) := by
  intro i j k l a b h ea eb
  simp only [placed7] at ea eb
  have ne : q a ≠ q b := by
    rcases lt_or_gt_of_ne (show a ≠ b by omega) with r|r
    · exact (lt _ _ r (by omega)).ne
    · exact (lt _ _ r (by omega)).ne'
  exact balance (hp i (by omega)) (hp l (by omega)) (hp j (by omega)) (hp k (by omega))
    (hp a (by omega)) (hp b (by omega)) (lt _ _ (by omega) (by omega))
    (lt _ _ (by omega) (by omega)) ne ea eb

set_option maxHeartbeats 1200000 in
lemma increasing7 (q : ℕ → ℝ) (pos : ∀ i < 7, 0 < q i)
    (lt : ∀ i j, i < j → j < 7 → q i < q j)
    (start : 1 < q 0*q 1*q 2*q 4) :
    OrderedSeven.Increasing (fun i j k => score (q i) (q j) (q k)) := by
  have wk : ∀ i j, i ≤ j → j < 7 → q i ≤ q j := by
    intro i j h hj
    rcases h.eq_or_lt with rfl|h
    · exact le_rfl
    · exact (lt i j h hj).le
  have four : ∀ i j k l, i < j → j < k → k < l → l < 7 → 4 ≤ l → 1 < q i*q j*q k*q l := by
    intro i j k l a b c d lb
    have p0 := pos 0 (by decide)
    have p1 := pos 1 (by decide)
    have p2 := pos 2 (by decide)
    have p4 := pos 4 (by decide)
    exact start.trans_le (mul_le_mul (mul_le_mul (mul_le_mul (wk 0 i (by omega) (by omega))
      (wk 1 j (by omega) (by omega)) p1.le (pos i (by omega)).le)
      (wk 2 k (by omega) (by omega)) p2.le (mul_pos (pos i (by omega)) (pos j (by omega))).le)
      (wk 4 l (by omega) d) p4.le
      (mul_pos (mul_pos (pos i (by omega)) (pos j (by omega))) (pos k (by omega))).le)
  intro a b c d e g H
  have A : c = g ∨ score (q a) (q b) (q c) < score (q a) (q b) (q g) := by
    rcases eq_or_ne c g with h|h
    · exact Or.inl h
    right
    rw [← rotate (q c) (q a) (q b),← rotate (q g) (q a) (q b)]
    apply step4 (pos _ (by omega)) (pos _ (by omega)) (pos _ (by omega))
      (lt c g (by omega) (by omega))
    convert four a b c g (by omega) (by omega) (by omega) (by omega)  (by omega) using 1
    ring
  have B : b = e ∨ score (q a) (q b) (q g) < score (q a) (q e) (q g) := by
    rcases eq_or_ne b e with h|h
    · exact Or.inl h
    right
    rw [rotate (q a) (q b) (q g),rotate (q a) (q e) (q g)]
    apply step4 (pos _ (by omega)) (pos _ (by omega)) (pos _ (by omega))
      (lt b e (by omega) (by omega))
    convert four a b e g (by omega) (by omega) (by omega) (by omega)  (by omega) using 1
    ring
  have C : a = d ∨ score (q a) (q e) (q g) < score (q d) (q e) (q g) := by
    rcases eq_or_ne a d with h|h
    · exact Or.inl h
    exact Or.inr (step4 (pos _ (by omega)) (pos _ (by omega)) (pos _ (by omega))
      (lt a d (by omega) (by omega)) (four a d e g (by omega) (by omega) (by omega) (by omega) (by omega) ))
  rcases A with rfl|A <;> rcases B with rfl|B <;> rcases C with rfl|C
  · omega
  all_goals first | assumption | exact A.trans B | exact A.trans C | exact B.trans C | exact (A.trans B).trans C


set_option maxHeartbeats 1200000 in
theorem selected7 {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    (p : ℕ → ℝ²) (ps : ∀ i < 7, p i ∈ X) (t : ℝ² → ℝ) (A : ℝ)
    (nz0 : ∀ i < 7, t (p i) ≠ 0)
    (lt : ∀ i j, i < j → j < 7 → (t (p i))^2 < (t (p j))^2)
    (start : 1 < (t (p 0))^2*(t (p 1))^2*(t (p 2))^2*(t (p 4))^2)
    (metric : ∀ z : ℝ², ∃ h k : ℝ, ∀ i < 7, gap (t (p i)) h k = A*dist (p i) z^2) :
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y := by
  let q := fun i => (t (p i))^2
  have ne : ∀ i j, i < j → j < 7 → t (p i) ≠ t (p j) :=
    fun i j ij j8 e => (lt i j ij j8).ne (congrArg (fun z : ℝ => z^2) e)
  refine of_ordered7 gp p ps (fun i j ij j8 e => ne i j ij j8 (congrArg t e))
    (fun i j k => score (q i) (q j) (q k))
    (increasing7 q (fun i hi => sq_pos_of_ne_zero (nz0 i hi)) lt start)
    (unique7 q (fun i hi => sq_pos_of_ne_zero (nz0 i hi)) lt)
    (fun r => 4*(A*r^2)) ?_
  intro i j k ij jk k8 r circ
  obtain ⟨o,ho⟩ := circ
  obtain ⟨h,l,metric'⟩ := metric o
  symm
  apply radius (h:=h) (k:=l) (nz0 i (by omega)) (nz0 j (by omega)) (nz0 k k8)
    (ne i j ij (by omega)) (ne i k (ij.trans jk) k8) (ne j k jk k8)
  · rw [metric' i (by omega),ho _ (by simp)]
  · rw [metric' j (by omega),ho _ (by simp)]
  · rw [metric' k k8,ho _ (by simp)]

end HyperbolaEight
namespace HyperbolaEight

lemma from_image (T : Finset ℝ²) (v : ℝ² → ℝ) {n : ℕ} (big : n ≤ (T.image v).card) :
    ∃ p : ℕ → ℝ², (∀ i < n, p i ∈ T) ∧ (∀ i j, i < j → j < n → v (p i) < v (p j)) := by
  obtain ⟨W,ws,wc⟩ := exists_subset_card_eq big
  have pre : ∀ i : Fin n, ∃ x ∈ T, v x = W.orderEmbOfFin wc i :=
    fun i => mem_image.mp (ws (W.orderEmbOfFin_mem wc i))
  choose b bt bv using pre
  let p : ℕ → ℝ² := fun i => if h : i < n then b ⟨i,h⟩ else 0
  refine ⟨p,fun i h => by simpa [p,h] using bt ⟨i,h⟩,?_⟩
  intro i j ij jn
  have ilt := ij.trans jn
  change v (p i) < v (p j)
  simp only [p, dif_pos ilt, dif_pos jn, bv]
  exact (W.orderEmbOfFin wc).strictMono (show (⟨i,ilt⟩ : Fin n) < ⟨j,jn⟩ from ij)

set_option maxHeartbeats 1600000 in
lemma ten_image {X S : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    (sx : S ⊆ X) (u v : ℝ² → ℝ) (card : 10 ≤ (S.image (fun p => u p ^ 2)).card) {A : ℝ} (_pos : 0 < A)
    (hyp : ∀ x ∈ S, u x * v x = 1)
    (iso : ∀ x y : ℝ², (u x-u y)^2+(v x-v y)^2 = A*dist x y^2) :
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y := by
  have inv : ∀ x ∈ S, (u x)⁻¹ = v x := fun x hx => inv_eq_of_mul_eq_one_right (hyp x hx)
  obtain ⟨p,ps,lt⟩ := from_image S (fun p => u p ^ 2) card
  let q := fun i => (u (p i))^2
  have un : ∀ i < 10, u (p i) ≠ 0 := fun i hi => left_ne_zero_of_mul ((hyp _ (ps i hi)).trans_ne one_ne_zero)
  have qp : ∀ i < 10, 0 < q i := fun i h => sq_pos_of_ne_zero (un i h)
  have eqv : ∀ i < 10, (v (p i))^2 = (q i)⁻¹ := by
    intro i hi
    rw [← inv _ (ps i hi),inv_pow]
  by_cases high : 1 < q 3*q 4*q 5*q 7
  · refine selected7 gp (fun i => p (i+3)) (fun i h => sx (ps _ (by omega))) u A
      (fun i h => un _ (by omega)) (fun i j ij j8 => lt _ _ (by omega) (by omega)) high ?_
    intro z
    refine ⟨u z,v z,?_⟩
    intro i hi
    unfold gap
    rw [inv _ (ps (i+3) (by omega)),iso]
  · have low : q 2*q 4*q 5*q 6 < 1 := by
      have h : q 2 < q 3 := lt _ _ (by decide) (by decide)
      have h' : q 6 < q 7 := lt _ _ (by decide) (by decide)
      have z := mul_pos (qp 4 (by decide)) (qp 5 (by decide))
      have a := mul_lt_mul_of_pos_right h (mul_pos z (qp 6 (by decide)))
      have b := mul_lt_mul_of_pos_left h' (mul_pos (qp 3 (by decide)) z)
      linarith
    refine selected7 gp (fun i => p (6-i)) (fun i h => sx (ps _ (by omega))) v A
      (fun i h => right_ne_zero_of_mul ((hyp _ (ps (6-i) (by omega))).trans_ne one_ne_zero)) ?_ ?_ ?_
    · intro i j ij j8
      rw [eqv _ (by omega),eqv _ (by omega)]
      exact (inv_lt_inv₀ (qp _ (by omega)) (qp _ (by omega))).mpr
        (lt (6-j) (6-i) (by omega) (by omega))
    · change 1 < (v (p 6))^2*(v (p 5))^2*(v (p 4))^2*(v (p 2))^2
      rw [eqv 6 (by decide),eqv 5 (by decide),eqv 4 (by decide),eqv 2 (by decide),
        ← mul_inv_rev,← mul_inv_rev,← mul_inv_rev,← mul_assoc,← mul_assoc]
      have zp := mul_pos (mul_pos (mul_pos (qp 2 (by decide)) (qp 4 (by decide))) (qp 5 (by decide))) (qp 6 (by decide))
      exact (one_lt_inv₀ zp).mpr low
    · intro z
      refine ⟨v z,u z,?_⟩
      intro i hi
      unfold gap
      rw [← inv _ (ps (6-i) (by omega)),inv_inv,inv _ (ps (6-i) (by omega)),add_comm,iso]


end HyperbolaEight

namespace ConicSelection

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/reductions/Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H2.R1.H4.R1.lean (via LTS Wiki)
lemma ext2 {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma sq_sum_ne_zero {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) : a ^ 2 + b ^ 2 ≠ 0 := by
  intro h0
  have ha : a ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  have hb : b ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  rcases h with h | h
  · exact h (sq_eq_zero_iff.mp ha)
  · exact h (sq_eq_zero_iff.mp hb)

lemma ne_sq_sum_ne_zero {u v : ℝ²} (h : u ≠ v) :
    (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 ≠ 0 := by
  apply sq_sum_ne_zero
  by_contra h0
  push Not at h0
  apply h
  exact ext2 (sub_eq_zero.mp h0.1) (sub_eq_zero.mp h0.2)

lemma collinear_le_two {X : Finset ℝ²} (hNT : NonTrilinear (X : Set ℝ²))
    {α β γ : ℝ} (hnz : α ^ 2 + β ^ 2 ≠ 0) :
    (X.filter (fun z : ℝ² => α * z 0 + β * z 1 + γ = 0)).card ≤ 2 := by
  by_contra h3
  push Not at h3
  obtain ⟨S, hSX, hS3⟩ := exists_subset_card_eq
    (by omega : 3 ≤ (X.filter (fun z : ℝ² => α * z 0 + β * z 1 + γ = 0)).card)
  obtain ⟨z₁, z₂, z₃, h12, h13, h23, hSeq⟩ := card_eq_three.mp hS3
  have hz₁ := mem_filter.mp (hSX (by rw [hSeq]; simp : z₁ ∈ S))
  have hz₂ := mem_filter.mp (hSX (by rw [hSeq]; simp : z₂ ∈ S))
  have hz₃ := mem_filter.mp (hSX (by rw [hSeq]; simp : z₃ ∈ S))
  apply hNT hz₁.1 hz₂.1 hz₃.1 h12 h23 h13
  · rw [collinear_iff_exists_forall_eq_smul_vadd]
    have hdet : (z₂ 0 - z₁ 0) * (z₃ 1 - z₁ 1) - (z₂ 1 - z₁ 1) * (z₃ 0 - z₁ 0) = 0 := by
      have e1 : α * (z₂ 0 - z₁ 0) + β * (z₂ 1 - z₁ 1) = 0 := by linarith [hz₁.2, hz₂.2]
      have e2 : α * (z₃ 0 - z₁ 0) + β * (z₃ 1 - z₁ 1) = 0 := by linarith [hz₁.2, hz₃.2]
      have idA : α * ((z₂ 0 - z₁ 0) * (z₃ 1 - z₁ 1) - (z₂ 1 - z₁ 1) * (z₃ 0 - z₁ 0)) = 0 := by
        linear_combination (z₃ 1 - z₁ 1) * e1 - (z₂ 1 - z₁ 1) * e2
      have idB : β * ((z₂ 0 - z₁ 0) * (z₃ 1 - z₁ 1) - (z₂ 1 - z₁ 1) * (z₃ 0 - z₁ 0)) = 0 := by
        linear_combination (z₂ 0 - z₁ 0) * e2 - (z₃ 0 - z₁ 0) * e1
      rcases eq_or_ne α 0 with rfl | ha
      · have hb : β ≠ 0 := by intro hb; rw [hb] at hnz; simp at hnz
        exact (mul_eq_zero.mp idB).resolve_left hb
      · exact (mul_eq_zero.mp idA).resolve_left ha
    refine ⟨z₁, z₂ - z₁, fun w hw => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | hw3
    · refine ⟨0, by simp⟩
    · refine ⟨1, by simp⟩
    · rw [hw3]
      have nz21 : (z₂ 0 - z₁ 0) ^ 2 + (z₂ 1 - z₁ 1) ^ 2 ≠ 0 := ne_sq_sum_ne_zero h12.symm
      rcases ne_or_eq (z₂ 0 - z₁ 0) 0 with hdx | hdx
      · refine ⟨(z₃ 0 - z₁ 0) / (z₂ 0 - z₁ 0), ?_⟩
        apply ext2
        · simp [vadd_eq_add]; field_simp; ring
        · simp [vadd_eq_add]; field_simp; linarith
      · have hdy : z₂ 1 - z₁ 1 ≠ 0 := by
          intro hdy; rw [hdx, hdy] at nz21; simp at nz21
        have hdx3 : z₃ 0 - z₁ 0 = 0 := by
          rw [hdx] at hdet; simp at hdet
          exact hdet.resolve_left hdy
        refine ⟨(z₃ 1 - z₁ 1) / (z₂ 1 - z₁ 1), ?_⟩
        apply ext2
        · simp [vadd_eq_add, hdx]; linarith
        · simp [vadd_eq_add]; field_simp; ring

lemma factor {A B C : ℝ} (nd : A^2+B^2 ≠ 0) :
    ∃ u v K : ℝ, 0 < u^2+v^2 ∧ ∀ x y : ℝ, A*(x^2-y^2)+B*(2*x*y)=C →
      (u*x+v*y)*(v*x-u*y)=K := by
  rcases eq_or_ne A 0 with rfl | h
  · have bn : B ≠ 0 := by intro h; rw [h] at nd; norm_num at nd
    refine ⟨0,1,C/(2*B),by norm_num,?_⟩
    intro x y eq
    apply (eq_div_iff (by positivity : (2:ℝ)*B ≠ 0)).mpr
    linear_combination eq
  · let v := B + Real.sqrt (A^2+B^2)
    have vv : v^2 - A^2 = 2*B*v := by
      unfold v
      nlinarith [Real.sq_sqrt (show 0 ≤ A^2+B^2 by positivity)]
    refine ⟨A,v,v*C,by positivity,?_⟩
    intro x y eq
    linear_combination v*eq + x*y*vv


/-- In a nondegenerate chart either sign of K allows normalization by a similarity.
The antipodal exclusion gives the full image cardinality after squaring. -/
lemma scaled {X S : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    (sx : S ⊆ X) (card : 10 ≤ S.card) (u v : ℝ² → ℝ) {D K : ℝ}
    (pos : 0 < D) (nk : K ≠ 0)
    (hyp : ∀ x ∈ S, u x * v x = K)
    (iso : ∀ x y : ℝ², (u x-u y)^2+(v x-v y)^2 = D*dist x y^2)
    (apart : ∀ x ∈ S, ∀ y ∈ S, u x = -u y → v x = -v y → x = y) :
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y := by
  obtain ⟨a,b,prod,ab⟩ : ∃ a b : ℝ, a*b = K ∧ a^2 = b^2 := by
    rcases lt_or_gt_of_ne nk with h|h
    · refine ⟨Real.sqrt (-K),-Real.sqrt (-K),?_,by ring⟩
      rw [mul_neg,← sq,Real.sq_sqrt (by linarith),neg_neg]
    · exact ⟨Real.sqrt K,Real.sqrt K,by rw [← sq,Real.sq_sqrt h.le],rfl⟩
  have na : a ≠ 0 := left_ne_zero_of_mul (prod.trans_ne nk)
  have nb : b ≠ 0 := right_ne_zero_of_mul (prod.trans_ne nk)
  refine HyperbolaEight.ten_image gp sx (fun x => u x/a) (fun x => v x/b)
    ?_ (A:=D/a^2) (by positivity) ?_ ?_
  · refine card.trans (ge_of_eq (card_image_of_injOn ?_))
    intro x hx y hy eq
    change (u x/a)^2 = (u y/a)^2 at eq
    have ux : u x ≠ 0 := left_ne_zero_of_mul ((hyp x hx).trans_ne nk)
    rw [div_pow, div_pow] at eq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((div_left_inj' (pow_ne_zero 2 na)).mp eq) with h | h
    · have h' : v x = v y := by
        apply mul_left_cancel₀ ux
        rw [hyp x hx, h, hyp y hy]
      have e := iso x y
      rw [h, h', sub_self, sub_self] at e
      norm_num at e
      exact e.resolve_left pos.ne'
    · apply apart x hx y hy h
      apply mul_left_cancel₀ ux
      rw [hyp x hx, mul_neg, h, neg_mul, neg_neg, hyp y hy]
  · intro x hx
    rw [div_mul_div_comm,hyp x hx,prod,div_self nk]
  · intro x y
    rw [← sub_div,← sub_div, div_pow,div_pow,← ab,← add_div,iso]
    ring

set_option maxHeartbeats 1500000 in
theorem rectangular {X S : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    (sx : S ⊆ X) (card : 10 ≤ S.card) (M : ℝ²) (A B C : ℝ)
    (nd : A^2+B^2 ≠ 0)
    (onCurve : ∀ p ∈ S, A*((4*p 0-M 0)^2-(4*p 1-M 1)^2)+B*(2*(4*p 0-M 0)*(4*p 1-M 1)) = C)
    (asym : ∀ p ∈ S, ∀ q ∈ S, 4*(p 0+q 0) = 2*M 0 → 4*(p 1+q 1) = 2*M 1 → p = q) :
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y := by
  obtain ⟨u,v,K,pos,f⟩ := factor (C:=C) nd
  let U := fun p : ℝ² => u*(4*p 0-M 0)+v*(4*p 1-M 1)
  let V := fun p : ℝ² => v*(4*p 0-M 0)-u*(4*p 1-M 1)
  have hyp : ∀ x ∈ S, U x * V x = K := fun x hx => f _ _ (onCurve x hx)
  have nk : K ≠ 0 := by
    intro k0
    have lu := collinear_le_two gp.1
      (α:=4*u) (β:=4*v) (γ:=-(u*M 0+v*M 1)) (by nlinarith)
    have lv := collinear_le_two gp.1
      (α:=4*v) (β:=-(4*u)) (γ:=u*M 1-v*M 0) (by nlinarith)
    have sub : S ⊆ (X.filter (fun p => 4*u*p 0 + 4*v*p 1 + -(u*M 0+v*M 1) = 0)) ∪
        (X.filter (fun p => 4*v*p 0 + -(4*u)*p 1 + (u*M 1-v*M 0) = 0)) := by
      intro x hx
      rcases mul_eq_zero.mp ((hyp x hx).trans k0) with g|g
      · exact mem_union_left _ (mem_filter.mpr ⟨sx hx,by unfold U at g; linarith⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨sx hx,by unfold V at g; linarith⟩)
    have z := (card_le_card sub).trans (card_union_le _ _)
    omega
  refine scaled gp sx card U V (D:=16*(u^2+v^2)) (by positivity) nk hyp ?_ ?_
  · intro x y
    unfold U V
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
      Real.dist_eq, sq_abs, sq_abs]
    ring
  · intro p hp q hq hU hV
    unfold U at hU
    unfold V at hV
    apply asym p hp q hq
    · apply mul_left_cancel₀ pos.ne'
      linear_combination u * hU + v * hV
    · apply mul_left_cancel₀ pos.ne'
      linear_combination v * hU - u * hV

end ConicSelection

open ConicSelection

set_option maxHeartbeats 1500000 in
/-- The rich case holds with ten points. M is four times the centre, so
the last hypothesis rules out two distinct points whose sum is M/2. -/
theorem ConicSelection.ten : ∀ (X : Finset ℝ²), InGeneralPosition (X : Set ℝ²) →
  ∀ (A B D E F : ℝ), (A ≠ 0 ∨ B ≠ 0) →
  ∀ Z ⊆ X, 10 ≤ Z.card →
  (∀ p ∈ Z, A * (p 0 ^ 2 - p 1 ^ 2) + 2 * B * (p 0 * p 1) + D * p 0 + E * p 1 + F = 0) →
  (∀ p ∈ Z, ∀ q ∈ Z, p ≠ q →
    (A ^ 2 + B ^ 2) * (p 0 + q 0) + (A * D + B * E) ≠ 0 ∨
    (A ^ 2 + B ^ 2) * (p 1 + q 1) - (A * E - B * D) ≠ 0) →
  ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y := by
  intro X gp A B D E F nz Z sub card curve apart
  have nd := sq_sum_ne_zero nz
  let M : ℝ² := !₂[-2 * (A*D+B*E) / (A^2+B^2), 2 * (A*E-B*D) / (A^2+B^2)]
  have m₀ : (A^2+B^2) * M 0 = -2 * (A*D+B*E) := by
    change (A^2+B^2) * (-2 * (A*D+B*E) / (A^2+B^2)) = _
    field_simp
  have m₁ : (A^2+B^2) * M 1 = 2 * (A*E-B*D) := by
    change (A^2+B^2) * (2 * (A*E-B*D) / (A^2+B^2)) = _
    field_simp
  have hx : A*M 0 + B*M 1 = -2*D := by
    apply mul_left_cancel₀ nd
    linear_combination A*m₀ + B*m₁
  have hy : B*M 0 - A*M 1 = -2*E := by
    apply mul_left_cancel₀ nd
    linear_combination B*m₀ - A*m₁
  apply rectangular gp sub card M A B
    (A*((M 0)^2-(M 1)^2)+B*(2*M 0*M 1)-16*F) nd
  · intro p hp
    linear_combination 16 * curve p hp - 8 * p 0 * hx - 8 * p 1 * hy
  · intro p hp q hq h₀ h₁
    by_contra ne
    rcases apart p hp q hq ne with h|h
    · apply h
      linear_combination (A^2+B^2)/4 * h₀ + 1/2 * m₀
    · apply h
      linear_combination (A^2+B^2)/4 * h₁ + 1/2 * m₁

theorem OMA.Leaf_R1_H3_R3_H1_R1_H2_R1_H3_R2_H1 : OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1_H3_R2.H1 := by
  intro X gp A B D E F nz Z sub card curve apart
  exact ConicSelection.ten X gp A B D E F nz Z sub (by omega) curve apart


-- ===== assembly =====
namespace OMA.Assembled827
open OMA in
/-- The whole target from the single open leaf
Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.H3.R2.H2. -/
theorem n_five_le_of_open_leaf
    (L : OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1_H3_R2.H2) :
    type_of% @Erdos827.erdos_827.variants.n_five_le :=
  OMA.R_Erdos827_erdos_827_variants_n_five_le_R1.main
    OMA.Leaf_R1_H1 OMA.Leaf_R1_H2
    (OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3.main
      (OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1.main
        OMA.Leaf_R1_H3_R3_H1_R1_H1
        (OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1.main
          OMA.Leaf_R1_H3_R3_H1_R1_H2_R1_H1
          OMA.Leaf_R1_H3_R3_H1_R1_H2_R1_H2
          (OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1_H3_R2.main
            OMA.Leaf_R1_H3_R3_H1_R1_H2_R1_H3_R2_H1 L)))
      OMA.Leaf_R1_H3_R3_H2)
end OMA.Assembled827

#print axioms OMA.Assembled827.n_five_le_of_open_leaf

