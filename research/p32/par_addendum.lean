
/- ## Prover 32: parallelogram 4-sets, formally (8·#par ≤ #quads, hence #par ≤ 2830) -/

namespace OMA.Erdos827P32
open Finset EuclideanGeometry
open OMA.Erdos827P27

/-- A 4-set Q is a parallelogram if it has a labelling a,b,c,d with a + b = c + d
(the diagonals ab and cd bisect each other). -/
def IsPar (Q : Finset ℝ²) : Prop :=
  ∃ a b c d : ℝ², Q = {a, b, c, d} ∧ a + b = c + d ∧ a ≠ c ∧ a ≠ d

noncomputable def parSets (X : Finset ℝ²) : Finset (Finset ℝ²) := by
  classical exact (X.powersetCard 4).filter IsPar

lemma mem_parSets {X Q : Finset ℝ²} : Q ∈ parSets X ↔ Q ⊆ X ∧ Q.card = 4 ∧ IsPar Q := by
  classical
  unfold parSets; simp [mem_powersetCard, and_assoc]

lemma mem_quads {X : Finset ℝ²} (q : (ℝ² × ℝ²) × (ℝ² × ℝ²)) : q ∈ quads X ↔
    (q.1.1 ∈ X ∧ q.1.2 ∈ X) ∧ (q.2.1 ∈ X ∧ q.2.2 ∈ X) ∧
      q.1.1 + q.1.2 = q.2.1 + q.2.2 ∧ q.1.1 ≠ q.2.1 ∧ q.1.1 ≠ q.2.2 := by
  classical
  unfold quads; simp [and_assoc]

/-- The four points of a nontrivial solution of a + b = c + d in a set without 3-APs are
pairwise distinct. -/
lemma quad_distinct {X : Finset ℝ²} (hX : NoAP3 X) {a b c d : ℝ²} (ha : a ∈ X) (hb : b ∈ X)
    (hc : c ∈ X) (hd : d ∈ X) (hs : a + b = c + d) (hac : a ≠ c) (had : a ≠ d) :
    a ≠ b ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl
    have hcd : c = d := hX a ha c hc d hd hs.symm
    subst hcd
    apply hac
    have h2 : (2:ℝ) • a = (2:ℝ) • c := by rw [two_smul, two_smul]; exact hs
    exact smul_right_injective _ (by norm_num : (2:ℝ) ≠ 0) h2
  · rintro rfl
    apply had
    have : b + a = b + d := by rw [add_comm b a]; exact hs
    exact add_left_cancel this
  · rintro rfl
    apply hac
    have : a + b = c + b := hs
    exact add_right_cancel this
  · rintro rfl
    have hab : a = b := hX c hc a ha b hb hs
    subst hab
    apply hac
    have h2 : (2:ℝ) • a = (2:ℝ) • c := by rw [two_smul, two_smul]; exact hs
    exact smul_right_injective _ (by norm_num : (2:ℝ) ≠ 0) h2

set_option maxHeartbeats 2000000 in
/-- Each parallelogram 4-set of a set without 3-APs is the image of at least 8 quadruples. -/
theorem eight_mul_par_le_quads {X : Finset ℝ²} (hX : NoAP3 X) :
    8 * (parSets X).card ≤ (quads X).card := by
  classical
  let f : (ℝ² × ℝ²) × (ℝ² × ℝ²) → Finset ℝ² := fun q => {q.1.1, q.1.2, q.2.1, q.2.2}
  have hmaps : ∀ q ∈ quads X, f q ∈ parSets X := by
    intro q hq
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, hs, hn1, hn2⟩ := (mem_quads q).mp hq
    obtain ⟨d1, d2, d3, d4⟩ := quad_distinct hX h1 h2 h3 h4 hs hn1 hn2
    refine mem_parSets.mpr ⟨?_, ?_, ⟨_, _, _, _, rfl, hs, hn1, hn2⟩⟩
    · intro x hx
      simp only [f, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    · simp only [f]
      rw [card_insert_of_notMem, card_insert_of_notMem, card_pair d4]
      · simp [d2, d3]
      · simp [d1, hn1, hn2]
  have hfib : ∀ Q ∈ parSets X, 8 ≤ ((quads X).filter (fun q => f q = Q)).card := by
    intro Q hQ
    obtain ⟨hQX, hQ4, a, b, c, d, rfl, hs, hac, had⟩ := mem_parSets.mp hQ
    have ha : a ∈ X := hQX (by simp)
    have hb : b ∈ X := hQX (by simp)
    have hc : c ∈ X := hQX (by simp)
    have hd : d ∈ X := hQX (by simp)
    obtain ⟨hab, hbc, hbd, hcd⟩ := quad_distinct hX ha hb hc hd hs hac had
    have hba := hab.symm; have hca := hac.symm; have hda := had.symm
    have hcb := hbc.symm; have hdb := hbd.symm; have hdc := hcd.symm
    let L : List ((ℝ² × ℝ²) × (ℝ² × ℝ²)) :=
      [((a, b), (c, d)), ((b, a), (c, d)), ((a, b), (d, c)), ((b, a), (d, c)),
       ((c, d), (a, b)), ((d, c), (a, b)), ((c, d), (b, a)), ((d, c), (b, a))]
    have hnd : L.Nodup := by
      simp [L, Prod.ext_iff, hab, hac, had, hbc, hbd, hcd, hba, hca, hda, hcb, hdb, hdc]
    have e1 : a + b = c + d := hs
    have e2 : b + a = c + d := by rw [add_comm]; exact hs
    have e3 : a + b = d + c := by rw [hs, add_comm]
    have e4 : b + a = d + c := by rw [add_comm, hs, add_comm]
    have e5 := e1.symm; have e6 := e2.symm; have e7 := e3.symm; have e8 := e4.symm
    have hsub : L.toFinset ⊆ (quads X).filter (fun q => f q = {a, b, c, d}) := by
      intro q hq
      simp only [L, List.mem_toFinset, List.mem_cons, List.mem_nil_iff, or_false] at hq
      rw [mem_filter, mem_quads]
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩ <;> dsimp only [f] <;>
        first
        | assumption
        | (ext x; simp only [mem_insert, mem_singleton]; tauto)
    have h8 : L.length = 8 := rfl
    have := card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd, h8] at this
    exact this
  have := mul_card_image_le_card_of_maps_to hmaps 8 hfib
  exact this

/-- **#parallelograms ≤ 2830** for 37 points in general position (formal version of prover 27's
numerically-checked remark). -/
theorem par_card_le_2830 {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²)) (h37 : X.card = 37) :
    (parSets X).card ≤ 2830 := by
  have h1 := eight_mul_par_le_quads (noAP3_of_noThreeOnLine (noThreeOnLine_of_nonTrilinear gp.1))
  have h2 := quads_card_le_37 gp h37
  omega

/-- A parallelogram 4-set is never orthocentric (its diagonal-complement pair {a,c},{b,d} has
b - d = c - a, so perpendicularity would force a = c). Hence in prover 22's decomposition
#RectPairs = #one-pair + 2·#par + 6·#orth the classes are disjoint. -/
theorem par_not_orth {X Q : Finset ℝ²} (hX : NoAP3 X) (hQ : Q ∈ parSets X) : ¬ IsOrth Q := by
  intro ho
  obtain ⟨hQX, hQ4, a, b, c, d, rfl, hs, hac, had⟩ := mem_parSets.mp hQ
  have ha : a ∈ X := hQX (by simp)
  have hb : b ∈ X := hQX (by simp)
  have hc : c ∈ X := hQX (by simp)
  have hd : d ∈ X := hQX (by simp)
  obtain ⟨hab, hbc, hbd, hcd⟩ := quad_distinct hX ha hb hc hd hs hac had
  have hp := isOrth_perp hQ4 ho (p := a) (q := c) (r := b) (s := d) (by simp) (by simp) (by simp)
    (by simp) hac hab had (Ne.symm hbc) hcd hbd
  have h0 : a 0 + b 0 = c 0 + d 0 := by
    have := congrArg (fun v : ℝ² => v 0) hs; simpa using this
  have h1 : a 1 + b 1 = c 1 + d 1 := by
    have := congrArg (fun v : ℝ² => v 1) hs; simpa using this
  apply ne_sq_sum_ne_zero hac
  unfold Perp at hp
  have e0 : b 0 - d 0 = -(a 0 - c 0) := by linarith
  have e1 : b 1 - d 1 = -(a 1 - c 1) := by linarith
  rw [e0, e1] at hp
  linarith

theorem par_orth_disjoint {X : Finset ℝ²} (hX : NoAP3 X) : Disjoint (parSets X) (orthSets X) := by
  rw [Finset.disjoint_left]
  intro Q hP hO
  exact par_not_orth hX hP (mem_orthSets.mp hO).2.2

end OMA.Erdos827P32

#print axioms OMA.Erdos827P32.eight_mul_par_le_quads
#print axioms OMA.Erdos827P32.par_card_le_2830
#print axioms OMA.Erdos827P32.par_not_orth
#print axioms OMA.Erdos827P32.par_orth_disjoint
