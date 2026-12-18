module

public import Banff.Flip
public import Banff.Covering

@[expose] public section

/-!
# Lemma 3.2 of Ervin–Jackson: turning a covering pair into a source/sink pair

If `(i, j)` is a covering pair, there is a sequence of source mutations (or
sink mutations) avoiding `i` and `j` after which `i` is a source (resp. `j`
is a sink), and the arrow `i → j` is still present.

The proof mutates the upstream set `A = {a | a ⇝ i} \ {i}` in an order where
each vertex is a source of the remaining induced subquiver (possible since
`A` is acyclic in the relevant case).  Mutating at a source only flips
incident arrows, so after mutating a set `S` the quiver is `flip Q S`, and
the invariant that no arrow points from the remaining set into `S` is
preserved.  The sink case is dual.
-/

namespace Banff

attribute [local instance] Classical.propDecidable

open ClusterQuiver

variable {V : Type} [Fintype V] {Q : ClusterQuiver V}

theorem flip_empty : flip Q (∅ : Set V) = Q := by
  ext i j
  rw [flip_b_of_not_cross]
  simp

/-- Auxiliary induction for the source sequence: mutate the remaining set
`T` (upstream of `i`, acyclic) one source at a time. -/
theorem exists_flip_sequence_source_aux {i : V}
    (hup : ∀ c, Q.Reach c i → ¬ Relation.TransGen Q.Arrow c c) :
    ∀ (n : ℕ) (S T : Finset V), T.card = n → Disjoint S T →
      (∀ k ∈ S ∪ T, Q.Reach k i ∧ k ≠ i) →
      (∀ a, Q.Reach a i → a = i ∨ a ∈ S ∪ T) →
      (∀ s ∈ S, ∀ t ∈ T, ¬ Q.Arrow t s) →
      ∃ L : List V, (∀ k ∈ L, k ∈ T) ∧
        L.foldl (fun R k => R.mutate k) (flip Q ↑S) = flip Q ↑(S ∪ T) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro S T hcard hdisj hmem hcover hinv
      by_cases hT : T = ∅
      · subst hT
        exact ⟨[], by simp, by simp⟩
      · obtain ⟨k₀, hk₀⟩ : T.Nonempty := Finset.ne_empty_iff_nonempty.mp hT
        -- Choose `k ∈ T` a source of the induced subquiver on `T`.
        have hacyc : (Q.restrict ↑T).Acyclic :=
          acyclic_restrict_of_forall_not_transGen (fun a ha =>
            hup a (hmem a (Finset.mem_union_right S (by exact ha))).1)
        haveI : Nonempty ↥(↑T : Set V) := ⟨⟨k₀, by exact hk₀⟩⟩
        obtain ⟨⟨k, hkT⟩, hk⟩ := exists_source_of_acyclic hacyc
        have hkT' : k ∈ T := hkT
        have hkS : k ∉ S := fun hkS =>
          Finset.disjoint_left.mp hdisj hkS hkT'
        have hki : Q.Reach k i ∧ k ≠ i :=
          hmem k (Finset.mem_union_right S hkT')
        -- `k` is a source in `flip Q ↑S`.
        have hksource : (flip Q ↑S).Source k := by
          intro x hx
          rw [arrow_flip_iff] at hx
          rcases hx with ⟨hcross, harr⟩ | ⟨hcross, harr⟩
          · -- Cross case: `x ∈ S` and `k → x` in `Q`, against the invariant.
            have hxS : x ∈ S := by
              rcases hcross with ⟨hxS, -⟩ | ⟨-, hkS'⟩
              · exact hxS
              · exact absurd hkS' (by simpa using hkS)
            exact hinv x hxS k hkT' harr
          · -- Non-cross case: `x → k` in `Q`.
            by_cases hxT : x ∈ T
            · exact hk ⟨x, by exact hxT⟩ harr
            · by_cases hxi : x = i
              · subst hxi
                exact hup x (Q.reach_refl x)
                  (Relation.TransGen.head' harr hki.1)
              · have hxreach : Q.Reach x i :=
                  Q.reach_trans (Q.reach_of_arrow harr) hki.1
                rcases hcover x hxreach with rfl | hxST
                · exact hxi rfl
                · have hxS : x ∈ S := by
                    rcases Finset.mem_union.mp hxST with h | h
                    · exact h
                    · exact absurd h hxT
                  exact hcross (Or.inl ⟨by exact hxS, by simpa using hkS⟩)
        -- Mutate at `k` and apply the induction hypothesis.
        have hcard' : (T.erase k).card < n := by
          rw [← hcard]
          exact Finset.card_erase_lt_of_mem hkT'
        have hunion : insert k S ∪ T.erase k = S ∪ T := by
          ext x
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
          by_cases hxk : x = k
          · subst hxk
            simp [hkT']
          · simp [hxk]
        obtain ⟨L, hLmem, hL⟩ := ih _ hcard' (insert k S) (T.erase k) rfl
          (by
            rw [Finset.disjoint_left]
            intro x hx hxT
            simp only [Finset.mem_insert] at hx
            rcases hx with rfl | hxS
            · exact (Finset.mem_erase.mp hxT).1 rfl
            · exact Finset.disjoint_left.mp hdisj hxS (Finset.mem_erase.mp hxT).2)
          (fun a ha => hmem a (hunion ▸ ha))
          (fun a ha => by
            rcases hcover a ha with rfl | haST
            · exact Or.inl rfl
            · exact Or.inr (hunion ▸ haST))
          (fun s hs t ht => by
            simp only [Finset.mem_insert] at hs
            rcases hs with rfl | hsS
            · exact hk ⟨t, by exact (Finset.mem_erase.mp ht).2⟩
            · exact hinv s hsS t (Finset.mem_erase.mp ht).2)
        refine ⟨k :: L, fun x hx => by
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hkT'
          · exact Finset.mem_erase.mp (hLmem x hx) |>.2, ?_⟩
        simp only [List.foldl_cons]
        rw [mutate_flip_of_source (by simpa using hkS) hksource]
        have e : insert k (↑S : Set V) = ↑(insert k S) := by
          simp [Finset.coe_insert]
        rw [e, hL, hunion]

/-- Auxiliary induction for the sink sequence (dual). -/
theorem exists_flip_sequence_sink_aux {j : V}
    (hdown : ∀ c, Q.Reach j c → ¬ Relation.TransGen Q.Arrow c c) :
    ∀ (n : ℕ) (S T : Finset V), T.card = n → Disjoint S T →
      (∀ k ∈ S ∪ T, Q.Reach j k ∧ k ≠ j) →
      (∀ a, Q.Reach j a → a = j ∨ a ∈ S ∪ T) →
      (∀ s ∈ S, ∀ t ∈ T, ¬ Q.Arrow s t) →
      ∃ L : List V, (∀ k ∈ L, k ∈ T) ∧
        L.foldl (fun R k => R.mutate k) (flip Q ↑S) = flip Q ↑(S ∪ T) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro S T hcard hdisj hmem hcover hinv
      by_cases hT : T = ∅
      · subst hT
        exact ⟨[], by simp, by simp⟩
      · obtain ⟨k₀, hk₀⟩ : T.Nonempty := Finset.ne_empty_iff_nonempty.mp hT
        have hacyc : (Q.restrict ↑T).Acyclic :=
          acyclic_restrict_of_forall_not_transGen (fun a ha =>
            hdown a (hmem a (Finset.mem_union_right S (by exact ha))).1)
        haveI : Nonempty ↥(↑T : Set V) := ⟨⟨k₀, by exact hk₀⟩⟩
        obtain ⟨⟨k, hkT⟩, hk⟩ := exists_sink_of_acyclic hacyc
        have hkT' : k ∈ T := hkT
        have hkS : k ∉ S := fun hkS =>
          Finset.disjoint_left.mp hdisj hkS hkT'
        have hkj : Q.Reach j k ∧ k ≠ j :=
          hmem k (Finset.mem_union_right S hkT')
        have hksink : (flip Q ↑S).Sink k := by
          intro x hx
          rw [arrow_flip_iff] at hx
          rcases hx with ⟨hcross, harr⟩ | ⟨hcross, harr⟩
          · -- Cross case: `x ∈ S` and `x → k` in `Q`, against the invariant.
            have hxS : x ∈ S := by
              rcases hcross with ⟨hkS', -⟩ | ⟨-, hxS⟩
              · exact absurd hkS' (by simpa using hkS)
              · exact hxS
            exact hinv x hxS k hkT' harr
          · -- Non-cross case: `k → x` in `Q`.
            by_cases hxT : x ∈ T
            · exact hk ⟨x, by exact hxT⟩ harr
            · by_cases hxj : x = j
              · subst hxj
                exact hdown x (Q.reach_refl x)
                  (Relation.TransGen.tail' hkj.1 harr)
              · have hxreach : Q.Reach j x :=
                  Q.reach_trans hkj.1 (Q.reach_of_arrow harr)
                rcases hcover x hxreach with rfl | hxST
                · exact hxj rfl
                · have hxS : x ∈ S := by
                    rcases Finset.mem_union.mp hxST with h | h
                    · exact h
                    · exact absurd h hxT
                  exact hcross (Or.inr ⟨by simpa using hkS, by exact hxS⟩)
        have hcard' : (T.erase k).card < n := by
          rw [← hcard]
          exact Finset.card_erase_lt_of_mem hkT'
        have hunion : insert k S ∪ T.erase k = S ∪ T := by
          ext x
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
          by_cases hxk : x = k
          · subst hxk
            simp [hkT']
          · simp [hxk]
        obtain ⟨L, hLmem, hL⟩ := ih _ hcard' (insert k S) (T.erase k) rfl
          (by
            rw [Finset.disjoint_left]
            intro x hx hxT
            simp only [Finset.mem_insert] at hx
            rcases hx with rfl | hxS
            · exact (Finset.mem_erase.mp hxT).1 rfl
            · exact Finset.disjoint_left.mp hdisj hxS (Finset.mem_erase.mp hxT).2)
          (fun a ha => hmem a (hunion ▸ ha))
          (fun a ha => by
            rcases hcover a ha with rfl | haST
            · exact Or.inl rfl
            · exact Or.inr (hunion ▸ haST))
          (fun s hs t ht => by
            simp only [Finset.mem_insert] at hs
            rcases hs with rfl | hsS
            · exact hk ⟨t, by exact (Finset.mem_erase.mp ht).2⟩
            · exact hinv s hsS t (Finset.mem_erase.mp ht).2)
        refine ⟨k :: L, fun x hx => by
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hkT'
          · exact Finset.mem_erase.mp (hLmem x hx) |>.2, ?_⟩
        simp only [List.foldl_cons]
        rw [mutate_flip_of_sink (by simpa using hkS) hksink]
        have e : insert k (↑S : Set V) = ↑(insert k S) := by
          simp [Finset.coe_insert]
        rw [e, hL, hunion]

/-- If no cycle reaches `i`, mutating the upstream set makes `i` a source,
preserving an arrow `i → j` and avoiding `i, j`. -/
theorem exists_source_sequence {i j : V} (harr : Q.Arrow i j)
    (hup : ∀ c, Q.Reach c i → ¬ Relation.TransGen Q.Arrow c c) :
    ∃ L : List V, (∀ k ∈ L, k ≠ i ∧ k ≠ j) ∧
      (L.foldl (fun R k => R.mutate k) Q).Source i ∧
      (L.foldl (fun R k => R.mutate k) Q).Arrow i j := by
  set T : Finset V := Finset.univ.filter (fun a => Q.Reach a i ∧ a ≠ i) with hT
  have hTmem : ∀ a, a ∈ T ↔ Q.Reach a i ∧ a ≠ i := by
    intro a
    simp [hT]
  obtain ⟨L, hLmem, hL⟩ := exists_flip_sequence_source_aux hup T.card ∅ T rfl
    (Finset.disjoint_empty_left T)
    (fun k hk => (hTmem k).mp (by simpa using hk))
    (fun a ha => by
      by_cases hai : a = i
      · exact Or.inl hai
      · exact Or.inr (Finset.mem_union_right ∅ ((hTmem a).mpr ⟨ha, hai⟩)))
    (fun s hs => by simp at hs)
  have hji : ¬ Q.Reach j i := fun h =>
    hup i (Q.reach_refl i) (Relation.TransGen.head' harr h)
  have hiT : i ∉ T := fun h => ((hTmem i).mp h).2 rfl
  have hjT : j ∉ T := fun h => hji ((hTmem j).mp h).1
  refine ⟨L, fun k hk => ⟨((hTmem k).mp (hLmem k hk)).2, fun hkj => ?_⟩, ?_, ?_⟩
  · subst hkj
    exact hji ((hTmem k).mp (hLmem k hk)).1
  · -- `i` is a source in `flip Q ↑T`.
    rw [show L.foldl (fun R k => R.mutate k) Q = flip Q ↑T by
      have h := hL
      simp only [Finset.empty_union] at h
      simp only [Finset.coe_empty, flip_empty] at h
      exact h]
    intro x hx
    rw [arrow_flip_iff] at hx
    rcases hx with ⟨hcross, harr'⟩ | ⟨hcross, harr'⟩
    · have hxT : x ∈ T := by
        rcases hcross with ⟨hxT, -⟩ | ⟨-, hiT'⟩
        · exact hxT
        · exact absurd hiT' (by simpa using hiT)
      exact hup i (Q.reach_refl i)
        (Relation.TransGen.head' harr' ((hTmem x).mp hxT).1)
    · by_cases hxi : x = i
      · subst hxi
        exact Q.arrow_irrefl x harr'
      · have hxT : x ∈ T := (hTmem x).mpr
          ⟨Q.reach_of_arrow harr', hxi⟩
        exact hcross (Or.inl ⟨by exact hxT, by simpa using hiT⟩)
  · rw [show L.foldl (fun R k => R.mutate k) Q = flip Q ↑T by
      have h := hL
      simp only [Finset.empty_union] at h
      simp only [Finset.coe_empty, flip_empty] at h
      exact h]
    show 0 < (flip Q ↑T).b i j
    rw [flip_b_of_not_cross]
    · exact harr
    · simp only [Finset.mem_coe, not_and, not_or]
      constructor
      · intro hiT' _
        exact hiT hiT'
      · intro _ hjT'
        exact hjT hjT'

/-- Dual: if no cycle is reachable from `j`, mutating the downstream set
makes `j` a sink, preserving an arrow `i → j` and avoiding `i, j`. -/
theorem exists_sink_sequence {i j : V} (harr : Q.Arrow i j)
    (hdown : ∀ c, Q.Reach j c → ¬ Relation.TransGen Q.Arrow c c) :
    ∃ L : List V, (∀ k ∈ L, k ≠ i ∧ k ≠ j) ∧
      (L.foldl (fun R k => R.mutate k) Q).Sink j ∧
      (L.foldl (fun R k => R.mutate k) Q).Arrow i j := by
  set T : Finset V := Finset.univ.filter (fun a => Q.Reach j a ∧ a ≠ j) with hT
  have hTmem : ∀ a, a ∈ T ↔ Q.Reach j a ∧ a ≠ j := by
    intro a
    simp [hT]
  obtain ⟨L, hLmem, hL⟩ := exists_flip_sequence_sink_aux hdown T.card ∅ T rfl
    (Finset.disjoint_empty_left T)
    (fun k hk => (hTmem k).mp (by simpa using Finset.mem_union_right ∅ hk))
    (fun a ha => by
      by_cases haj : a = j
      · exact Or.inl haj
      · exact Or.inr (Finset.mem_union_right ∅ ((hTmem a).mpr ⟨ha, haj⟩)))
    (fun s hs => by simp at hs)
  have hji : ¬ Q.Reach j i := fun h =>
    hdown j (Q.reach_refl j) (Relation.TransGen.tail' h harr)
  have hiT : i ∉ T := fun h => hji ((hTmem i).mp h).1
  have hjT : j ∉ T := fun h => ((hTmem j).mp h).2 rfl
  have hfold : L.foldl (fun R k => R.mutate k) Q = flip Q ↑T := by
    have h := hL
    simp only [Finset.empty_union] at h
    simp only [Finset.coe_empty, flip_empty] at h
    exact h
  refine ⟨L, fun k hk => ⟨fun hki => ?_, ((hTmem k).mp (hLmem k hk)).2⟩, ?_, ?_⟩
  · subst hki
    exact hji ((hTmem k).mp (hLmem k hk)).1
  · rw [hfold]
    intro x hx
    rw [arrow_flip_iff] at hx
    rcases hx with ⟨hcross, harr'⟩ | ⟨hcross, harr'⟩
    · have hxT : x ∈ T := by
        rcases hcross with ⟨hjT', -⟩ | ⟨-, hxT⟩
        · exact absurd hjT' (by simpa using hjT)
        · exact hxT
      exact hdown j (Q.reach_refl j)
        (Relation.TransGen.tail' ((hTmem x).mp hxT).1 harr')
    · by_cases hxj : x = j
      · subst hxj
        exact Q.arrow_irrefl x harr'
      · have hxT : x ∈ T := (hTmem x).mpr
          ⟨Q.reach_of_arrow harr', hxj⟩
        exact hcross (Or.inr ⟨by simpa using hjT, by exact hxT⟩)
  · rw [hfold]
    show 0 < (flip Q ↑T).b i j
    rw [flip_b_of_not_cross]
    · exact harr
    · simp only [Finset.mem_coe, not_and, not_or]
      constructor
      · intro hiT' _
        exact hiT hiT'
      · intro _ hjT'
        exact hjT hjT'

/-- **Ervin–Jackson Lemma 3.2.** From a covering pair `(i, j)`, a mutation
sequence avoiding `i, j` makes `i` a source or `j` a sink, preserving the
arrow `i → j`. -/
theorem exists_source_or_sink_sequence {i j : V}
    (hcov : Q.CoveringPair i j) :
    ∃ L : List V, (∀ k ∈ L, k ≠ i ∧ k ≠ j) ∧
      (L.foldl (fun R k => R.mutate k) Q).Arrow i j ∧
      ((L.foldl (fun R k => R.mutate k) Q).Source i ∨
       (L.foldl (fun R k => R.mutate k) Q).Sink j) := by
  rcases coveringPair_cycle_dichotomy hcov with hup | hdown
  · obtain ⟨L, hL, hsource, harr⟩ := exists_source_sequence hcov.1 hup
    exact ⟨L, hL, harr, Or.inl hsource⟩
  · obtain ⟨L, hL, hsink, harr⟩ := exists_sink_sequence hcov.1 hdown
    exact ⟨L, hL, harr, Or.inr hsink⟩

end Banff
