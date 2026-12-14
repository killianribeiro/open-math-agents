

/- # Prover 35: the per-pair fibre of RectPairs under the conic cap

For a pair Z = {a,a'} let F_Z be the 4-sets Q ⊇ Z with RectSym Q Z (the fibre of RectPairs over Z).
With s = a + a' and the "doubled squared" coordinates (complex: (2b - s)^2 - (a - a')^2)
  V0 b = (2b0-s0)^2-(2b1-s1)^2-((a0-a'0)^2-(a1-a'1)^2),  V1 b = 2(2b0-s0)(2b1-s1)-2(a0-a'0)(a1-a'1),
every rectangular conic centred at mid(a,a') through a satisfies 4(rc p - rc a) = A V0 p + B V1 p.
So RectSym {a,a',b,c} {a,a'} forces V b ∥ V c, and conversely all c with V c ∥ V b lie on ONE
rectangular conic centred at mid(a,a') through a, a', b. The conic cap bounds that conic by 24
points of X (a centre-free half has ≥ half the points), so each b has ≤ 21 partners, and
double counting gives 2·#F_Z ≤ 21·(|X| - 2); for |X| = 37, #F_Z ≤ 367.
-/

namespace OMA.Erdos827P35
open Finset EuclideanGeometry OMA.Erdos827P27 OMA.Erdos827P29

/-- Prover 11's RectSym (verbatim). -/
def RectSym (Q Z : Finset ℝ²) : Prop := ∃ A B D E F : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧
  (∀ p ∈ Q, A * (p 0 ^ 2 - p 1 ^ 2) + 2 * B * (p 0 * p 1) + D * p 0 + E * p 1 + F = 0) ∧
  (∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → (A ^ 2 + B ^ 2) * (p 0 + q 0) + (A * D + B * E) = 0 ∧
      (A ^ 2 + B ^ 2) * (p 1 + q 1) - (A * E - B * D) = 0)

def V0 (a a' b : ℝ²) : ℝ :=
  (2 * b 0 - (a 0 + a' 0)) ^ 2 - (2 * b 1 - (a 1 + a' 1)) ^ 2 - ((a 0 - a' 0) ^ 2 - (a 1 - a' 1) ^ 2)

def V1 (a a' b : ℝ²) : ℝ :=
  2 * (2 * b 0 - (a 0 + a' 0)) * (2 * b 1 - (a 1 + a' 1)) - 2 * (a 0 - a' 0) * (a 1 - a' 1)

/-- The fibre of RectPairs over the pair {a,a'}. -/
noncomputable def fibre (X : Finset ℝ²) (a a' : ℝ²) : Finset (Finset ℝ²) :=
  open scoped Classical in
  (X.powersetCard 4).filter (fun Q => ({a, a'} : Finset ℝ²) ⊆ Q ∧ RectSym Q {a, a'})

/-- The partners of b for the pair {a,a'}. -/
noncomputable def partners (X : Finset ℝ²) (a a' b : ℝ²) : Finset ℝ² :=
  open scoped Classical in
  X.filter (fun c => c ≠ a ∧ c ≠ a' ∧ c ≠ b ∧ V0 a a' b * V1 a a' c - V1 a a' b * V0 a a' c = 0)

/-- A centred conic: the linear coefficients are forced by the centre. -/
lemma centre_coeffs {A B D E s0 s1 : ℝ} (hAB : A ^ 2 + B ^ 2 ≠ 0)
    (h1 : (A ^ 2 + B ^ 2) * s0 + (A * D + B * E) = 0)
    (h2 : (A ^ 2 + B ^ 2) * s1 - (A * E - B * D) = 0) :
    D = -(A * s0 + B * s1) ∧ E = A * s1 - B * s0 := by
  constructor
  · have h : (A ^ 2 + B ^ 2) * (D + (A * s0 + B * s1)) = 0 := by
      linear_combination A * h1 + B * h2
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h hAB
    · linarith
  · have h : (A ^ 2 + B ^ 2) * (E - (A * s1 - B * s0)) = 0 := by
      linear_combination B * h1 - A * h2
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h hAB
    · linarith

/-- For a rectangular conic centred at mid(a,a') through a, every point p of the conic
satisfies A·V0 p + B·V1 p = 0. -/
lemma rc_V {a a' p : ℝ²} {A B D E F : ℝ} (hAB : A ^ 2 + B ^ 2 ≠ 0)
    (h1 : (A ^ 2 + B ^ 2) * (a 0 + a' 0) + (A * D + B * E) = 0)
    (h2 : (A ^ 2 + B ^ 2) * (a 1 + a' 1) - (A * E - B * D) = 0)
    (ha : A * (a 0 ^ 2 - a 1 ^ 2) + 2 * B * (a 0 * a 1) + D * a 0 + E * a 1 + F = 0)
    (hp : A * (p 0 ^ 2 - p 1 ^ 2) + 2 * B * (p 0 * p 1) + D * p 0 + E * p 1 + F = 0) :
    A * V0 a a' p + B * V1 a a' p = 0 := by
  obtain ⟨hD, hE⟩ := centre_coeffs hAB h1 h2
  subst hD hE
  unfold V0 V1
  linear_combination 4 * hp - 4 * ha

/-- Converse: with D, E chosen for the centre mid(a,a') and F for a, the conic contains every p
with A·V0 p + B·V1 p = 0. -/
lemma V_rc {a a' p : ℝ²} {A B : ℝ} (hp : A * V0 a a' p + B * V1 a a' p = 0) :
    A * (p 0 ^ 2 - p 1 ^ 2) + 2 * B * (p 0 * p 1) + (-(A * (a 0 + a' 0) + B * (a 1 + a' 1))) * p 0
      + (A * (a 1 + a' 1) - B * (a 0 + a' 0)) * p 1
      + (-(A * (a 0 ^ 2 - a 1 ^ 2) + 2 * B * (a 0 * a 1)
          + (-(A * (a 0 + a' 0) + B * (a 1 + a' 1))) * a 0
          + (A * (a 1 + a' 1) - B * (a 0 + a' 0)) * a 1)) = 0 := by
  unfold V0 V1 at hp
  linear_combination hp / 4

lemma V_zero {a a' b : ℝ²} (h0 : V0 a a' b = 0) (h1 : V1 a a' b = 0) : b = a ∨ b = a' := by
  have key : ((2 * b 0 - 2 * a 0) ^ 2 + (2 * b 1 - 2 * a 1) ^ 2) *
      ((2 * b 0 - 2 * a' 0) ^ 2 + (2 * b 1 - 2 * a' 1) ^ 2) = V0 a a' b ^ 2 + V1 a a' b ^ 2 := by
    unfold V0 V1; ring
  rw [h0, h1] at key
  have key' : ((2 * b 0 - 2 * a 0) ^ 2 + (2 * b 1 - 2 * a 1) ^ 2) *
      ((2 * b 0 - 2 * a' 0) ^ 2 + (2 * b 1 - 2 * a' 1) ^ 2) = 0 := by rw [key]; ring
  rcases mul_eq_zero.mp key' with h | h
  · left
    have e0 : (2 * b 0 - 2 * a 0) ^ 2 = 0 := by nlinarith [sq_nonneg (2 * b 0 - 2 * a 0), sq_nonneg (2 * b 1 - 2 * a 1)]
    have e1 : (2 * b 1 - 2 * a 1) ^ 2 = 0 := by nlinarith [sq_nonneg (2 * b 0 - 2 * a 0), sq_nonneg (2 * b 1 - 2 * a 1)]
    have f0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp e0
    have f1 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp e1
    exact ext2 (by linarith) (by linarith)
  · right
    have e0 : (2 * b 0 - 2 * a' 0) ^ 2 = 0 := by nlinarith [sq_nonneg (2 * b 0 - 2 * a' 0), sq_nonneg (2 * b 1 - 2 * a' 1)]
    have e1 : (2 * b 1 - 2 * a' 1) ^ 2 = 0 := by nlinarith [sq_nonneg (2 * b 0 - 2 * a' 0), sq_nonneg (2 * b 1 - 2 * a' 1)]
    have f0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp e0
    have f1 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp e1
    exact ext2 (by linarith) (by linarith)

lemma V_self_left (a a' : ℝ²) : V0 a a' a = 0 ∧ V1 a a' a = 0 := by
  unfold V0 V1; constructor <;> ring

lemma V_self_right (a a' : ℝ²) : V0 a a' a' = 0 ∧ V1 a a' a' = 0 := by
  unfold V0 V1; constructor <;> ring

/-- Any finite S has a subset W with no two distinct points p, q satisfying p + q = s
(s = twice a centre) and #S ≤ 2 #W. -/
lemma half_free (S : Finset ℝ²) (s : ℝ²) :
    ∃ W ⊆ S, (∀ p ∈ W, ∀ q ∈ W, p ≠ q → p + q ≠ s) ∧ S.card ≤ 2 * W.card := by
  classical
  let ord : ℝ² → Prop := fun p => 2 * p 0 < s 0 ∨ (2 * p 0 = s 0 ∧ 2 * p 1 ≤ s 1)
  let W := S.filter (fun p => ord p ∨ ∀ q ∈ S, p + q ≠ s)
  refine ⟨W, filter_subset _ _, ?_, ?_⟩
  · intro p hp q hq hne hpq
    have hp' := (mem_filter.mp hp)
    have hq' := (mem_filter.mp hq)
    have e0 : p 0 + q 0 = s 0 := by
      have := congrArg (fun v : ℝ² => v 0) hpq; simpa using this
    have e1 : p 1 + q 1 = s 1 := by
      have := congrArg (fun v : ℝ² => v 1) hpq; simpa using this
    rcases hp'.2 with hpo | hpn
    · rcases hq'.2 with hqo | hqn
      · rcases hpo with h | ⟨h, h'⟩ <;> rcases hqo with g | ⟨g, g'⟩
        · linarith
        · linarith
        · linarith
        · exact hne (ext2 (by linarith) (by linarith))
      · exact hqn p hp'.1 (by rw [add_comm]; exact hpq)
    · exact hpn q hq'.1 hpq
  · have hsub : S ⊆ W ∪ W.image (fun p => s - p) := by
      intro p hp
      by_cases hw : p ∈ W
      · exact mem_union_left _ hw
      · apply mem_union_right
        have hw' : ¬ (ord p ∨ ∀ q ∈ S, p + q ≠ s) := fun h => hw (mem_filter.mpr ⟨hp, h⟩)
        push Not at hw'
        obtain ⟨hno, q, hqS, hpq⟩ := hw'
        have e0 : p 0 + q 0 = s 0 := by
          have := congrArg (fun v : ℝ² => v 0) hpq; simpa using this
        have e1 : p 1 + q 1 = s 1 := by
          have := congrArg (fun v : ℝ² => v 1) hpq; simpa using this
        have hqeq : q = s - p := by rw [← hpq]; abel
        refine mem_image.mpr ⟨q, ?_, ?_⟩
        · refine mem_filter.mpr ⟨hqS, Or.inl ?_⟩
          have hno0 : s 0 ≤ 2 * p 0 := by
            by_contra h; push Not at h; exact hno (Or.inl h)
          rcases lt_or_eq_of_le hno0 with h | h
          · left; linarith
          · right
            refine ⟨by linarith, ?_⟩
            have hno1 : s 1 < 2 * p 1 := by
              by_contra h'; push Not at h'; exact hno (Or.inr ⟨h.symm, h'⟩)
            linarith
        · rw [hqeq]; abel
    calc S.card ≤ (W ∪ W.image (fun p => s - p)).card := card_le_card hsub
      _ ≤ W.card + (W.image (fun p => s - p)).card := card_union_le _ _
      _ ≤ W.card + W.card := Nat.add_le_add_left card_image_le _
      _ = 2 * W.card := by ring

/-- **Each b has at most 21 partners** (conic cap). -/
theorem partners_card_le {X : Finset ℝ²} (hX : NoThreeOnLine X) (hcap : ConicCap X)
    {a a' b : ℝ²} (ha : a ∈ X) (ha' : a' ∈ X) (hb : b ∈ X) (haa : a ≠ a') (hba : b ≠ a)
    (hba' : b ≠ a') : (partners X a a' b).card ≤ 21 := by
  classical
  set A := V1 a a' b with hA
  set B := -V0 a a' b with hB
  have hAB : A ≠ 0 ∨ B ≠ 0 := by
    by_contra h; push Not at h
    have h0 : V0 a a' b = 0 := by linarith [h.2]
    rcases V_zero h0 h.1 with h' | h'
    · exact hba h'
    · exact hba' h'
  set D := -(A * (a 0 + a' 0) + B * (a 1 + a' 1)) with hD
  set E := A * (a 1 + a' 1) - B * (a 0 + a' 0) with hE
  set F := -(A * (a 0 ^ 2 - a 1 ^ 2) + 2 * B * (a 0 * a 1) + D * a 0 + E * a 1) with hF
  set P := partners X a a' b with hP
  set S := insert a (insert a' (insert b P)) with hS
  have hPmem : ∀ c ∈ P, c ∈ X ∧ c ≠ a ∧ c ≠ a' ∧ c ≠ b ∧
      V0 a a' b * V1 a a' c - V1 a a' b * V0 a a' c = 0 := by
    intro c hc
    have := mem_filter.mp hc
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2⟩
  have hSX : S ⊆ X := by
    intro p hp
    rw [hS, mem_insert, mem_insert, mem_insert] at hp
    rcases hp with rfl | rfl | rfl | hp
    · exact ha
    · exact ha'
    · exact hb
    · exact (hPmem p hp).1
  have hScard : S.card = P.card + 3 := by
    have h1 : b ∉ P := fun h => (hPmem b h).2.2.2.1 rfl
    have h2 : a' ∉ insert b P := by
      rw [mem_insert]; rintro (h | h)
      · exact hba' h.symm
      · exact (hPmem a' h).2.2.1 rfl
    have h3 : a ∉ insert a' (insert b P) := by
      rw [mem_insert, mem_insert]; rintro (h | h | h)
      · exact haa h
      · exact hba h.symm
      · exact (hPmem a h).2.1 rfl
    rw [hS, card_insert_of_notMem h3, card_insert_of_notMem h2, card_insert_of_notMem h1]
  have hVS : ∀ p ∈ S, A * V0 a a' p + B * V1 a a' p = 0 := by
    intro p hp
    rw [hS, mem_insert, mem_insert, mem_insert] at hp
    rcases hp with rfl | rfl | rfl | hp
    · obtain ⟨h0, h1⟩ := V_self_left p a'; rw [h0, h1]; ring
    · obtain ⟨h0, h1⟩ := V_self_right a p; rw [h0, h1]; ring
    · rw [hA, hB]; ring
    · have := (hPmem p hp).2.2.2.2; rw [hA, hB]; linarith
  have hon : ∀ p ∈ S, A * (p 0 ^ 2 - p 1 ^ 2) + 2 * B * (p 0 * p 1) + D * p 0 + E * p 1 + F = 0 := by
    intro p hp
    have := V_rc (a := a) (a' := a') (p := p) (hVS p hp)
    rw [hD, hE, hF]; linarith
  obtain ⟨W, hWS, hWfree, hcardW⟩ := half_free S (a + a')
  have hW12 : W.card ≤ 12 := by
    apply hcap A B D E F hAB W (hWS.trans hSX) (fun p hp => hon p (hWS hp))
    intro p hp q hq hpq
    by_contra hcon
    push Not at hcon
    have hAB2 : A ^ 2 + B ^ 2 ≠ 0 := sq_add_sq_ne_zero_of hAB
    have g0 : (A ^ 2 + B ^ 2) * (p 0 + q 0 - (a 0 + a' 0)) = 0 := by
      rw [hD, hE] at hcon; linear_combination hcon.1
    have g1 : (A ^ 2 + B ^ 2) * (p 1 + q 1 - (a 1 + a' 1)) = 0 := by
      rw [hD, hE] at hcon; linear_combination hcon.2
    have k0 := (mul_eq_zero.mp g0).resolve_left hAB2
    have k1 := (mul_eq_zero.mp g1).resolve_left hAB2
    apply hWfree p hp q hq hpq
    apply ext2
    · simp; linarith
    · simp; linarith
  omega

/-- **Per-pair fibre bound.** Under the conic cap, 2·#{Q ⊇ {a,a'} : RectSym Q {a,a'}} ≤ 21·(|X|-2). -/
theorem fibre_card_le {X : Finset ℝ²} (hX : NoThreeOnLine X) (hcap : ConicCap X)
    {a a' : ℝ²} (ha : a ∈ X) (ha' : a' ∈ X) (haa : a ≠ a') :
    2 * (fibre X a a').card ≤ 21 * (X.card - 2) := by
  classical
  set Y := X \ {a, a'} with hY
  have hYcard : Y.card = X.card - 2 := by
    rw [hY, card_sdiff_of_subset (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> assumption),
      card_pair haa]
  -- each Q in the fibre meets Y in exactly 2 points
  have hinter : ∀ Q ∈ fibre X a a', (Y ∩ Q).card = 2 := by
    intro Q hQ
    have hQ' := mem_filter.mp hQ
    have hQX : Q ⊆ X := (mem_powersetCard.mp hQ'.1).1
    have hQ4 : Q.card = 4 := (mem_powersetCard.mp hQ'.1).2
    have e : Y ∩ Q = Q \ {a, a'} := by
      ext p; simp only [hY, mem_inter, mem_sdiff]
      constructor
      · rintro ⟨⟨_, h⟩, hq⟩; exact ⟨hq, h⟩
      · rintro ⟨hq, h⟩; exact ⟨⟨hQX hq, h⟩, hq⟩
    rw [e, card_sdiff_of_subset hQ'.2.1, card_pair haa, hQ4]
  -- each b lies in at most 21 of them
  have hdeg : ∀ b ∈ Y, ((fibre X a a').filter (fun Q => b ∈ Q)).card ≤ 21 := by
    intro b hbY
    have hbY' := mem_sdiff.mp hbY
    have hbX := hbY'.1
    have hba : b ≠ a := fun h => hbY'.2 (by simp [h])
    have hba' : b ≠ a' := fun h => hbY'.2 (by simp [h])
    refine le_trans ?_ (partners_card_le hX hcap ha ha' hbX haa hba hba')
    have hsub : (fibre X a a').filter (fun Q => b ∈ Q) ⊆
        (partners X a a' b).image (fun c => ({a, a', b, c} : Finset ℝ²)) := by
      intro Q hQ
      have hQf := mem_filter.mp hQ
      have hQ' := mem_filter.mp hQf.1
      have hQX : Q ⊆ X := (mem_powersetCard.mp hQ'.1).1
      have hQ4 : Q.card = 4 := (mem_powersetCard.mp hQ'.1).2
      have haQ : a ∈ Q := hQ'.2.1 (by simp)
      have ha'Q : a' ∈ Q := hQ'.2.1 (by simp)
      have hbQ : b ∈ Q := hQf.2
      have h3 : ({a, a', b} : Finset ℝ²) ⊆ Q := by
        intro p hp; simp at hp; rcases hp with rfl | rfl | rfl <;> assumption
      have h3c : ({a, a', b} : Finset ℝ²).card = 3 := by
        rw [card_insert_of_notMem (by simp; exact ⟨haa, fun h => hba h.symm⟩),
          card_pair (fun h => hba' h.symm)]
      have h1 : (Q \ {a, a', b}).card = 1 := by
        rw [card_sdiff_of_subset h3, h3c, hQ4]
      obtain ⟨c, hc⟩ := card_eq_one.mp h1
      have hcQ : c ∈ Q \ {a, a', b} := by rw [hc]; simp
      have hcQ' := mem_sdiff.mp hcQ
      have hca : c ≠ a := fun h => hcQ'.2 (by simp [h])
      have hca' : c ≠ a' := fun h => hcQ'.2 (by simp [h])
      have hcb : c ≠ b := fun h => hcQ'.2 (by simp [h])
      have hQeq : ({a, a', b, c} : Finset ℝ²) = Q := by
        apply eq_of_subset_of_card_le
        · intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl
          · exact haQ
          · exact ha'Q
          · exact hbQ
          · exact hcQ'.1
        · have h4 : ({a, a', b, c} : Finset ℝ²).card = 4 := by
            rw [card_insert_of_notMem (by simp; exact ⟨haa, fun h => hba h.symm, fun h => hca h.symm⟩),
              card_insert_of_notMem (by simp; exact ⟨fun h => hba' h.symm, fun h => hca' h.symm⟩),
              card_pair (fun h => hcb h.symm)]
          rw [hQ4, h4]
      refine mem_image.mpr ⟨c, ?_, hQeq⟩
      refine mem_filter.mpr ⟨hQX hcQ'.1, hca, hca', hcb, ?_⟩
      obtain ⟨A, B, D, E, F, hAB, hon, hsym⟩ := hQ'.2.2
      have hAB2 : A ^ 2 + B ^ 2 ≠ 0 := sq_add_sq_ne_zero_of hAB
      obtain ⟨h1, h2⟩ := hsym a (by simp) a' (by simp) haa
      have vb := rc_V (p := b) hAB2 h1 h2 (hon a haQ) (hon b hbQ)
      have vc := rc_V (p := c) hAB2 h1 h2 (hon a haQ) (hon c hcQ'.1)
      have gA : A * (V0 a a' b * V1 a a' c - V1 a a' b * V0 a a' c) = 0 := by
        linear_combination V1 a a' c * vb - V1 a a' b * vc
      have gB : B * (V0 a a' b * V1 a a' c - V1 a a' b * V0 a a' c) = 0 := by
        linear_combination V0 a a' b * vc - V0 a a' c * vb
      rcases hAB with h | h
      · exact (mul_eq_zero.mp gA).resolve_left h
      · exact (mul_eq_zero.mp gB).resolve_left h
    exact (card_le_card hsub).trans card_image_le
  have hsum := sum_card_inter_le (s := Y) (B := fibre X a a') (n := 21) hdeg
  have hsum2 : ∑ t ∈ fibre X a a', (Y ∩ t).card = 2 * (fibre X a a').card := by
    rw [sum_congr rfl hinter, sum_const, smul_eq_mul, mul_comm]
  rw [hsum2, hYcard] at hsum
  linarith

/-- For 37 points: every pair lies in at most 367 RectPairs 4-sets. -/
theorem fibre_card_le_37 {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²)) (h37 : X.card = 37)
    (hcap : ConicCap X) {a a' : ℝ²} (ha : a ∈ X) (ha' : a' ∈ X) (haa : a ≠ a') :
    (fibre X a a').card ≤ 367 := by
  have := fibre_card_le (noThreeOnLine_of_nonTrilinear gp.1) hcap ha ha' haa
  rw [h37] at this
  omega


/-- The 4-subsets of X on the rectangular conic (A,B,D,E,F) that contain a pair of points
symmetric about its centre. -/
noncomputable def symQuads (X : Finset ℝ²) (A B D E F : ℝ) : Finset (Finset ℝ²) :=
  open scoped Classical in
  ((X.filter (fun p => A * (p 0 ^ 2 - p 1 ^ 2) + 2 * B * (p 0 * p 1) + D * p 0 + E * p 1 + F = 0)).powersetCard 4).filter
    (fun Q => ∃ p ∈ Q, ∃ q ∈ Q, p ≠ q ∧ IsRefl A B D E F p q)

/-- Under the conic cap, a rectangular conic carries at most 24 points of X. -/
theorem conic_card_le_24 {X : Finset ℝ²} (hcap : ConicCap X) {A B D E F : ℝ} (hAB : A ≠ 0 ∨ B ≠ 0) :
    (X.filter (fun p => A * (p 0 ^ 2 - p 1 ^ 2) + 2 * B * (p 0 * p 1) + D * p 0 + E * p 1 + F = 0)).card ≤ 24 := by
  classical
  set S := X.filter (fun p => A * (p 0 ^ 2 - p 1 ^ 2) + 2 * B * (p 0 * p 1) + D * p 0 + E * p 1 + F = 0) with hS
  have hN : A ^ 2 + B ^ 2 ≠ 0 := sq_add_sq_ne_zero_of hAB
  set s : ℝ² := !₂[-(A * D + B * E) / (A ^ 2 + B ^ 2), (A * E - B * D) / (A ^ 2 + B ^ 2)] with hs
  obtain ⟨W, hWS, hWfree, hcardW⟩ := half_free S s
  have hW : W.card ≤ 12 := by
    apply hcap A B D E F hAB W (hWS.trans (filter_subset _ _)) (fun p hp => (mem_filter.mp (hWS hp)).2)
    intro p hp q hq hpq
    by_contra hcon
    push Not at hcon
    apply hWfree p hp q hq hpq
    apply ext2
    · simp [hs]; field_simp; linarith [hcon.1]
    · simp [hs]; field_simp; linarith [hcon.2]
  omega

/-- **One conic contributes at most 2772** (= 12·C(22,2), attained by prover 7's cs3450 conic). -/
theorem symQuads_card_le {X : Finset ℝ²} (hcap : ConicCap X) {A B D E F : ℝ} (hAB : A ≠ 0 ∨ B ≠ 0) :
    (symQuads X A B D E F).card ≤ 2772 := by
  classical
  set S := X.filter (fun p => A * (p 0 ^ 2 - p 1 ^ 2) + 2 * B * (p 0 * p 1) + D * p 0 + E * p 1 + F = 0) with hS
  have hN : A ^ 2 + B ^ 2 ≠ 0 := sq_add_sq_ne_zero_of hAB
  have hS24 : S.card ≤ 24 := conic_card_le_24 hcap hAB
  set C := symQuads X A B D E F with hC
  let P : ℝ² → Finset ℝ² → Prop := fun p Q => p ∈ Q ∧ ∃ q ∈ Q, q ≠ p ∧ IsRefl A B D E F p q
  -- each p lies in at most C(22,2) of them
  have hdeg : ∀ p ∈ S, (C.filter (fun Q => P p Q)).card ≤ 231 := by
    intro p hpS
    by_cases hex : ∃ q ∈ S, q ≠ p ∧ IsRefl A B D E F p q
    · obtain ⟨q, hqS, hqp, hrefl⟩ := hex
      have hsub : C.filter (fun Q => P p Q) ⊆
          (((S.erase p).erase q).powersetCard 2).image (fun T => insert p (insert q T)) := by
        intro Q hQ
        have hQ' := mem_filter.mp hQ
        have hQC := mem_filter.mp hQ'.1
        have hQS : Q ⊆ S := (mem_powersetCard.mp hQC.1).1
        have hQ4 : Q.card = 4 := (mem_powersetCard.mp hQC.1).2
        obtain ⟨hpQ, q', hq'Q, hq'p, hrefl'⟩ := hQ'.2
        have hqq : q' = q := isRefl_unique hN hrefl' hrefl
        subst hqq
        refine mem_image.mpr ⟨(Q.erase p).erase q', ?_, ?_⟩
        · refine mem_powersetCard.mpr ⟨?_, ?_⟩
          · intro x hx
            simp only [mem_erase] at hx ⊢
            exact ⟨hx.1, hx.2.1, hQS hx.2.2⟩
          · rw [card_erase_of_mem (mem_erase.mpr ⟨hq'p, hq'Q⟩), card_erase_of_mem hpQ, hQ4]
        · rw [insert_erase (mem_erase.mpr ⟨hq'p, hq'Q⟩), insert_erase hpQ]
      calc (C.filter (fun Q => P p Q)).card
          ≤ ((((S.erase p).erase q).powersetCard 2).image (fun T => insert p (insert q T))).card :=
            card_le_card hsub
        _ ≤ (((S.erase p).erase q).powersetCard 2).card := card_image_le
        _ = Nat.choose ((S.erase p).erase q).card 2 := card_powersetCard _ _
        _ ≤ Nat.choose 22 2 := by
            apply Nat.choose_le_choose
            rw [card_erase_of_mem (mem_erase.mpr ⟨hqp, hqS⟩), card_erase_of_mem hpS]
            omega
        _ = 231 := by decide
    · have : C.filter (fun Q => P p Q) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro Q hQ hPQ
        obtain ⟨_, q, hqQ, hqp, hrefl⟩ := hPQ
        have hQS : Q ⊆ S := (mem_powersetCard.mp (mem_filter.mp hQ).1).1
        exact hex ⟨q, hQS hqQ, hqp, hrefl⟩
      rw [this]; simp
  -- each Q is counted at least twice
  have htwo : ∀ Q ∈ C, 2 ≤ (S.filter (fun p => P p Q)).card := by
    intro Q hQ
    have hQC := mem_filter.mp hQ
    have hQS : Q ⊆ S := (mem_powersetCard.mp hQC.1).1
    obtain ⟨p, hpQ, q, hqQ, hpq, hrefl⟩ := hQC.2
    have hsub : ({p, q} : Finset ℝ²) ⊆ S.filter (fun p => P p Q) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_filter.mpr ⟨hQS hpQ, hpQ, q, hqQ, fun h => hpq h.symm, hrefl⟩
      · exact mem_filter.mpr ⟨hQS hqQ, hqQ, p, hpQ, hpq, isRefl_symm hrefl⟩
    calc 2 = ({p, q} : Finset ℝ²).card := (card_pair hpq).symm
      _ ≤ _ := card_le_card hsub
  have hdc : ∑ p ∈ S, (C.filter (fun Q => P p Q)).card = ∑ Q ∈ C, (S.filter (fun p => P p Q)).card := by
    simp only [card_filter]
    exact sum_comm
  have h1 : 2 * C.card ≤ ∑ Q ∈ C, (S.filter (fun p => P p Q)).card := by
    calc 2 * C.card = ∑ Q ∈ C, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum htwo
  have h2 : ∑ p ∈ S, (C.filter (fun Q => P p Q)).card ≤ S.card * 231 := by
    calc _ ≤ ∑ p ∈ S, 231 := sum_le_sum hdeg
      _ = S.card * 231 := by rw [sum_const, smul_eq_mul]
  have : S.card * 231 ≤ 24 * 231 := Nat.mul_le_mul_right _ hS24
  omega

/-! ### Tight per-pair bound: 309 = C(22,2) + C(13,2) (attained by cs3450) -/

lemma det_trans {b c d : ℝ²} {a a' : ℝ²} (hb : V0 a a' b ≠ 0 ∨ V1 a a' b ≠ 0)
    (hc : V0 a a' b * V1 a a' c - V1 a a' b * V0 a a' c = 0)
    (hd : V0 a a' b * V1 a a' d - V1 a a' b * V0 a a' d = 0) :
    V0 a a' c * V1 a a' d - V1 a a' c * V0 a a' d = 0 := by
  have g0 : V0 a a' b * (V0 a a' c * V1 a a' d - V1 a a' c * V0 a a' d) = 0 := by
    linear_combination V0 a a' c * hd - V0 a a' d * hc
  have g1 : V1 a a' b * (V0 a a' c * V1 a a' d - V1 a a' c * V0 a a' d) = 0 := by
    linear_combination V1 a a' c * hd - V1 a a' d * hc
  rcases hb with h | h
  · exact (mul_eq_zero.mp g0).resolve_left h
  · exact (mul_eq_zero.mp g1).resolve_left h

lemma V_ne {a a' b : ℝ²} (hba : b ≠ a) (hba' : b ≠ a') : V0 a a' b ≠ 0 ∨ V1 a a' b ≠ 0 := by
  by_contra h; push Not at h
  rcases V_zero h.1 h.2 with h' | h'
  · exact hba h'
  · exact hba' h'

/-- The class of b: b together with its partners. -/
noncomputable def cls (X : Finset ℝ²) (a a' b : ℝ²) : Finset ℝ² := insert b (partners X a a' b)

lemma mem_partners {X : Finset ℝ²} {a a' b c : ℝ²} :
    c ∈ partners X a a' b ↔ c ∈ X ∧ c ≠ a ∧ c ≠ a' ∧ c ≠ b ∧
      V0 a a' b * V1 a a' c - V1 a a' b * V0 a a' c = 0 := by
  classical
  unfold partners; rw [mem_filter]

lemma det_symm {a a' b c : ℝ²} (h : V0 a a' b * V1 a a' c - V1 a a' b * V0 a a' c = 0) :
    V0 a a' c * V1 a a' b - V1 a a' c * V0 a a' b = 0 := by linarith

lemma cls_eq {X : Finset ℝ²} {a a' b c : ℝ²} (hbX : b ∈ X) (hba : b ≠ a) (hba' : b ≠ a')
    (hc : c ∈ cls X a a' b) : cls X a a' c = cls X a a' b := by
  classical
  unfold cls at hc
  rcases mem_insert.mp hc with rfl | hc
  · rfl
  obtain ⟨hcX, hca, hca', hcb, hdet⟩ := mem_partners.mp hc
  have hvb := V_ne hba hba'
  have hvc := V_ne hca hca'
  ext x
  unfold cls
  simp only [mem_insert, mem_partners]
  constructor
  · rintro (rfl | ⟨hxX, hxa, hxa', hxc, hx⟩)
    · exact Or.inr ⟨hcX, hca, hca', hcb, hdet⟩
    · by_cases hxb : x = b
      · exact Or.inl hxb
      · exact Or.inr ⟨hxX, hxa, hxa', hxb, det_trans hvc (det_symm hdet) hx⟩
  · rintro (rfl | ⟨hxX, hxa, hxa', hxb, hx⟩)
    · exact Or.inr ⟨hbX, hba, hba', fun h => hcb h.symm, det_symm hdet⟩
    · by_cases hxc : x = c
      · exact Or.inl hxc
      · exact Or.inr ⟨hxX, hxa, hxa', hxc, det_trans hvb hdet hx⟩

lemma cls_card {X : Finset ℝ²} {a a' b : ℝ²} : (cls X a a' b).card = (partners X a a' b).card + 1 := by
  classical
  unfold cls
  rw [card_insert_of_notMem]
  intro h; exact (mem_partners.mp h).2.2.2.1 rfl

lemma cls_sub {X : Finset ℝ²} {a a' b : ℝ²} (hbX : b ∈ X) (hba : b ≠ a) (hba' : b ≠ a') :
    cls X a a' b ⊆ X \ {a, a'} := by
  classical
  intro x hx
  unfold cls at hx
  rcases mem_insert.mp hx with rfl | hx
  · simp [hbX, hba, hba']
  · obtain ⟨hxX, hxa, hxa', _, _⟩ := mem_partners.mp hx
    simp [hxX, hxa, hxa']

/-- Sum of partner counts over Y = X \ {a,a'} is at most 618 when |X| = 37. -/
theorem sum_partners_le {X : Finset ℝ²} (hX : NoThreeOnLine X) (hcap : ConicCap X) (h37 : X.card = 37)
    {a a' : ℝ²} (ha : a ∈ X) (ha' : a' ∈ X) (haa : a ≠ a') :
    ∑ b ∈ X \ {a, a'}, (partners X a a' b).card ≤ 618 := by
  classical
  set Y := X \ {a, a'} with hY
  have hYcard : Y.card = 35 := by
    rw [hY, card_sdiff_of_subset (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> assumption),
      card_pair haa, h37]
  have hmemY : ∀ b ∈ Y, b ∈ X ∧ b ≠ a ∧ b ≠ a' := by
    intro b hb; simp [hY] at hb; exact ⟨hb.1, hb.2.1, hb.2.2⟩
  have hYne : Y.Nonempty := by rw [← card_pos, hYcard]; norm_num
  obtain ⟨b0, hb0Y, hmax⟩ := exists_max_image Y (fun b => (cls X a a' b).card) hYne
  obtain ⟨hb0X, hb0a, hb0a'⟩ := hmemY b0 hb0Y
  set L := cls X a a' b0 with hL
  set K := L.card with hK
  have hLY : L ⊆ Y := cls_sub hb0X hb0a hb0a'
  have hK22 : K ≤ 22 := by
    rw [hK, hL, cls_card]
    have := partners_card_le hX hcap ha ha' hb0X haa hb0a hb0a'
    omega
  have hKpos : 1 ≤ K := by rw [hK, hL, cls_card]; omega
  have hKY : K ≤ 35 := by rw [← hYcard]; exact card_le_card hLY
  -- inside L every class is L
  have hin : ∀ b ∈ L, (partners X a a' b).card = K - 1 := by
    intro b hb
    obtain ⟨hbX, hba, hba'⟩ := hmemY b (hLY hb)
    have := cls_eq hb0X hb0a hb0a' hb
    have hc := cls_card (X := X) (a := a) (a' := a') (b := b)
    rw [this, ← hL, ← hK] at hc; omega
  -- outside L classes avoid L
  have hout : ∀ b ∈ Y \ L, (partners X a a' b).card + 1 ≤ min K (35 - K) := by
    intro b hb
    obtain ⟨hbY, hbL⟩ := mem_sdiff.mp hb
    obtain ⟨hbX, hba, hba'⟩ := hmemY b hbY
    have hdisj : Disjoint (cls X a a' b) L := by
      rw [disjoint_left]
      intro x hxb hxL
      have e1 := cls_eq hbX hba hba' hxb
      obtain ⟨hxX, hxa, hxa'⟩ := hmemY x (hLY hxL)
      have e2 := cls_eq hb0X hb0a hb0a' hxL
      apply hbL
      rw [hL, ← e2, e1]
      unfold cls; exact mem_insert_self _ _
    have hsub : cls X a a' b ⊆ Y \ L := by
      intro x hx
      exact mem_sdiff.mpr ⟨cls_sub hbX hba hba' hx, disjoint_left.mp hdisj hx⟩
    have h1 : (cls X a a' b).card ≤ 35 - K := by
      have := card_le_card hsub
      rw [card_sdiff_of_subset hLY, hYcard] at this; exact this
    have h2 : (cls X a a' b).card ≤ K := hmax b hbY
    rw [← cls_card]; exact le_min h2 h1
  have hsplit : ∑ b ∈ Y, (partners X a a' b).card =
      ∑ b ∈ L, (partners X a a' b).card + ∑ b ∈ Y \ L, (partners X a a' b).card := by
    rw [← sum_union disjoint_sdiff, union_sdiff_of_subset hLY]
  have hA : ∑ b ∈ L, (partners X a a' b).card = K * (K - 1) := by
    rw [sum_congr rfl hin, sum_const, smul_eq_mul]
  have hB : ∑ b ∈ Y \ L, (partners X a a' b).card ≤ (35 - K) * (min K (35 - K) - 1) := by
    calc _ ≤ ∑ b ∈ Y \ L, (min K (35 - K) - 1) := sum_le_sum (fun b hb => by have := hout b hb; omega)
      _ = (35 - K) * (min K (35 - K) - 1) := by
        rw [sum_const, smul_eq_mul, card_sdiff_of_subset hLY, hYcard]
  rw [hsplit, hA]
  have : K * (K - 1) + (35 - K) * (min K (35 - K) - 1) ≤ 618 := by
    interval_cases K <;> norm_num
  omega

/-- **Tight per-pair bound.** For 37 points in general position with the conic cap, each pair lies
in at most 309 RectPairs 4-sets; prover 7's cs3450 attains 309. -/
theorem fibre_card_le_309 {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²)) (h37 : X.card = 37)
    (hcap : ConicCap X) {a a' : ℝ²} (ha : a ∈ X) (ha' : a' ∈ X) (haa : a ≠ a') :
    (fibre X a a').card ≤ 309 := by
  classical
  have hX := noThreeOnLine_of_nonTrilinear gp.1
  set Y := X \ {a, a'} with hY
  have hinter : ∀ Q ∈ fibre X a a', (Y.filter (fun b => b ∈ Q)).card = 2 := by
    intro Q hQ
    have hQ' := mem_filter.mp hQ
    have hQX : Q ⊆ X := (mem_powersetCard.mp hQ'.1).1
    have hQ4 : Q.card = 4 := (mem_powersetCard.mp hQ'.1).2
    have e : Y.filter (fun b => b ∈ Q) = Q \ {a, a'} := by
      ext p; simp only [hY, mem_filter, mem_sdiff]
      constructor
      · rintro ⟨⟨_, h⟩, hq⟩; exact ⟨hq, h⟩
      · rintro ⟨hq, h⟩; exact ⟨⟨hQX hq, h⟩, hq⟩
    rw [e, card_sdiff_of_subset hQ'.2.1, card_pair haa, hQ4]
  have hdeg : ∀ b ∈ Y, ((fibre X a a').filter (fun Q => b ∈ Q)).card ≤ (partners X a a' b).card := by
    intro b hbY
    have hbY' := mem_sdiff.mp hbY
    have hbX := hbY'.1
    have hba : b ≠ a := fun h => hbY'.2 (by simp [h])
    have hba' : b ≠ a' := fun h => hbY'.2 (by simp [h])
    have hsub : (fibre X a a').filter (fun Q => b ∈ Q) ⊆
        (partners X a a' b).image (fun c => ({a, a', b, c} : Finset ℝ²)) := by
      intro Q hQ
      have hQf := mem_filter.mp hQ
      have hQ' := mem_filter.mp hQf.1
      have hQX : Q ⊆ X := (mem_powersetCard.mp hQ'.1).1
      have hQ4 : Q.card = 4 := (mem_powersetCard.mp hQ'.1).2
      have haQ : a ∈ Q := hQ'.2.1 (by simp)
      have ha'Q : a' ∈ Q := hQ'.2.1 (by simp)
      have hbQ : b ∈ Q := hQf.2
      have h3 : ({a, a', b} : Finset ℝ²) ⊆ Q := by
        intro p hp; simp at hp; rcases hp with rfl | rfl | rfl <;> assumption
      have h3c : ({a, a', b} : Finset ℝ²).card = 3 := by
        rw [card_insert_of_notMem (by simp; exact ⟨haa, fun h => hba h.symm⟩),
          card_pair (fun h => hba' h.symm)]
      have h1 : (Q \ {a, a', b}).card = 1 := by
        rw [card_sdiff_of_subset h3, h3c, hQ4]
      obtain ⟨c, hc⟩ := card_eq_one.mp h1
      have hcQ : c ∈ Q \ {a, a', b} := by rw [hc]; simp
      have hcQ' := mem_sdiff.mp hcQ
      have hca : c ≠ a := fun h => hcQ'.2 (by simp [h])
      have hca' : c ≠ a' := fun h => hcQ'.2 (by simp [h])
      have hcb : c ≠ b := fun h => hcQ'.2 (by simp [h])
      have hQeq : ({a, a', b, c} : Finset ℝ²) = Q := by
        apply eq_of_subset_of_card_le
        · intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl
          · exact haQ
          · exact ha'Q
          · exact hbQ
          · exact hcQ'.1
        · have h4 : ({a, a', b, c} : Finset ℝ²).card = 4 := by
            rw [card_insert_of_notMem (by simp; exact ⟨haa, fun h => hba h.symm, fun h => hca h.symm⟩),
              card_insert_of_notMem (by simp; exact ⟨fun h => hba' h.symm, fun h => hca' h.symm⟩),
              card_pair (fun h => hcb h.symm)]
          rw [hQ4, h4]
      refine mem_image.mpr ⟨c, ?_, hQeq⟩
      refine mem_partners.mpr ⟨hQX hcQ'.1, hca, hca', hcb, ?_⟩
      obtain ⟨A, B, D, E, F, hAB, hon, hsym⟩ := hQ'.2.2
      have hAB2 : A ^ 2 + B ^ 2 ≠ 0 := sq_add_sq_ne_zero_of hAB
      obtain ⟨h1, h2⟩ := hsym a (by simp) a' (by simp) haa
      have vb := rc_V (p := b) hAB2 h1 h2 (hon a haQ) (hon b hbQ)
      have vc := rc_V (p := c) hAB2 h1 h2 (hon a haQ) (hon c hcQ'.1)
      have gA : A * (V0 a a' b * V1 a a' c - V1 a a' b * V0 a a' c) = 0 := by
        linear_combination V1 a a' c * vb - V1 a a' b * vc
      have gB : B * (V0 a a' b * V1 a a' c - V1 a a' b * V0 a a' c) = 0 := by
        linear_combination V0 a a' b * vc - V0 a a' c * vb
      rcases hAB with h | h
      · exact (mul_eq_zero.mp gA).resolve_left h
      · exact (mul_eq_zero.mp gB).resolve_left h
    exact (card_le_card hsub).trans card_image_le
  have hdc : ∑ b ∈ Y, ((fibre X a a').filter (fun Q => b ∈ Q)).card =
      ∑ Q ∈ fibre X a a', (Y.filter (fun b => b ∈ Q)).card := by
    simp only [card_filter]
    exact sum_comm
  have h2 : ∑ Q ∈ fibre X a a', (Y.filter (fun b => b ∈ Q)).card = 2 * (fibre X a a').card := by
    rw [sum_congr rfl hinter, sum_const, smul_eq_mul, mul_comm]
  have h3 := sum_le_sum hdeg
  have h4 := sum_partners_le hX hcap h37 ha ha' haa
  rw [← hY] at h4
  rw [hdc, h2] at h3
  omega

end OMA.Erdos827P35

#print axioms OMA.Erdos827P35.partners_card_le
#print axioms OMA.Erdos827P35.fibre_card_le
#print axioms OMA.Erdos827P35.fibre_card_le_37
#print axioms OMA.Erdos827P35.conic_card_le_24
#print axioms OMA.Erdos827P35.symQuads_card_le
#print axioms OMA.Erdos827P35.fibre_card_le_309
