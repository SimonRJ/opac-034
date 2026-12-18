module

public import Banff.Classes

@[expose] public section

/-!
# Acyclic quivers are in `B'`

An acyclic quiver has a topological ordering (Szpilrajn extension of the
reachability partial order).  Hence, if it has any arrow, it has a source
with an outgoing arrow (and dually a sink with an incoming arrow), which
allows induction on the number of vertices using the `B'` source/sink step.
-/

namespace Banff

attribute [local instance] Classical.propDecidable

open ClusterQuiver

variable {V : Type} [Fintype V] {Q : ClusterQuiver V}

/-- In an acyclic quiver, mutual reachability implies equality. -/
theorem eq_of_reach_of_reach (hQ : Q.Acyclic) {i j : V}
    (hij : Q.Reach i j) (hji : Q.Reach j i) : i = j := by
  by_contra hne
  rw [Reach, Relation.reflTransGen_iff_eq_or_transGen] at hij
  rcases hij with rfl | hij
  · exact hne rfl
  · rw [Reach, Relation.reflTransGen_iff_eq_or_transGen] at hji
    rcases hji with rfl | hji
    · exact hne rfl
    · exact hQ i (Relation.TransGen.trans hij hji)

/-- An acyclic quiver admits a strict linear (topological) ordering of its
vertices extending the arrow relation. -/
theorem exists_strictLinearOrder_of_acyclic (hQ : Q.Acyclic) :
    ∃ s : V → V → Prop, IsStrictTotalOrder V s ∧ ∀ i j, Q.Arrow i j → s i j := by
  haveI : IsPartialOrder V Q.Reach :=
    { refl := fun i => Q.reach_refl i
      trans := fun _ _ _ hij hjk => Q.reach_trans hij hjk
      antisymm := fun i j hij hji => eq_of_reach_of_reach hQ hij hji }
  obtain ⟨r, hr, hrext⟩ := extend_partialOrder Q.Reach
  haveI := hr
  haveI : Std.Trichotomous (fun i j => r i j ∧ i ≠ j) :=
    ⟨fun i j h1 h2 => by
      by_cases hij : i = j
      · exact hij
      · exfalso
        rcases @Std.Total.total V r _ i j with h | h
        · exact h1 ⟨h, hij⟩
        · exact h2 ⟨h, fun he => hij he.symm⟩⟩
  haveI : Std.Irrefl (fun i j => r i j ∧ i ≠ j) :=
    ⟨fun i hi => hi.2 rfl⟩
  haveI : IsTrans V (fun i j => r i j ∧ i ≠ j) :=
    ⟨fun i j k hij hjk =>
      ⟨@IsTrans.trans V r _ i j k hij.1 hjk.1,
        fun he => hij.2 (@Std.Antisymm.antisymm V r _ i j hij.1 (he ▸ hjk.1))⟩⟩
  haveI : IsStrictOrder V (fun i j => r i j ∧ i ≠ j) := ⟨⟩
  exact ⟨fun i j => r i j ∧ i ≠ j, IsStrictTotalOrder.mk,
    fun i j harr => ⟨hrext i j (Q.reach_of_arrow harr),
      fun he => by subst he; exact Q.arrow_irrefl i harr⟩⟩

/-- An acyclic quiver with an arrow has a source with an outgoing arrow. -/
theorem exists_source_arrow_of_acyclic (hQ : Q.Acyclic)
    (hex : ∃ i j, Q.Arrow i j) : ∃ i j, Q.Arrow i j ∧ Q.Source i := by
  obtain ⟨s, hs, harrow⟩ := exists_strictLinearOrder_of_acyclic hQ
  haveI := hs
  letI : LinearOrder V := linearOrderOfSTO s
  -- The set of tails of arrows, as a finset.
  obtain ⟨i₀, j₀, h₀⟩ := hex
  set S : Finset V := Finset.univ.filter (fun i => ∃ j, Q.Arrow i j) with hS
  have hSne : S.Nonempty :=
    ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, j₀, h₀⟩⟩
  obtain ⟨i, hiS, himin⟩ :
      ∃ i ∈ S, ∀ j ∈ S, i ≤ j :=
    ⟨S.min' hSne, S.min'_mem hSne, fun j hj => S.min'_le j hj⟩
  obtain ⟨j, hj⟩ : ∃ j, Q.Arrow i j := (Finset.mem_filter.mp hiS).2
  refine ⟨i, j, hj, fun a ha => ?_⟩
  have haS : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ a, i, ha⟩
  have hlt : a < i := harrow a i ha
  exact not_lt_of_ge (himin a haS) hlt

/-- An acyclic quiver with an arrow has a sink with an incoming arrow. -/
theorem exists_sink_arrow_of_acyclic (hQ : Q.Acyclic)
    (hex : ∃ i j, Q.Arrow i j) : ∃ i j, Q.Arrow i j ∧ Q.Sink j := by
  obtain ⟨s, hs, harrow⟩ := exists_strictLinearOrder_of_acyclic hQ
  haveI := hs
  letI : LinearOrder V := linearOrderOfSTO s
  obtain ⟨i₀, j₀, h₀⟩ := hex
  set S : Finset V := Finset.univ.filter (fun j => ∃ i, Q.Arrow i j) with hS
  have hSne : S.Nonempty :=
    ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, i₀, h₀⟩⟩
  obtain ⟨j, hjS, hjmax⟩ :
      ∃ j ∈ S, ∀ i ∈ S, i ≤ j :=
    ⟨S.max' hSne, S.max'_mem hSne, fun i hi => S.le_max' i hi⟩
  obtain ⟨i, hi⟩ : ∃ i, Q.Arrow i j := (Finset.mem_filter.mp hjS).2
  refine ⟨i, j, hi, fun a ha => ?_⟩
  have haS : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ a, j, ha⟩
  have hlt : j < a := harrow j a ha
  exact not_lt_of_ge (hjmax a haS) hlt

/-- A full subquiver of an acyclic quiver is acyclic. -/
theorem acyclic_restrict (hQ : Q.Acyclic) (s : Set V) :
    (Q.restrict s).Acyclic := by
  intro i hi
  apply hQ i
  have key : ∀ {a : s}, Relation.TransGen (Q.restrict s).Arrow i a →
      Relation.TransGen Q.Arrow i a := by
    intro a ha
    induction ha with
    | single h => exact Relation.TransGen.single h
    | tail _ h ih => exact Relation.TransGen.tail ih h
  exact key hi

theorem acyclic_delete (hQ : Q.Acyclic) (i : V) : (Q.delete i).Acyclic :=
  acyclic_restrict hQ _

/-- Deleting a vertex strictly decreases the number of vertices. -/
theorem card_delete_lt (i : V) :
    Nat.card ↥(({i} : Set V)ᶜ) < Nat.card V := by
  have hsum := Set.ncard_add_ncard_compl ({i} : Set V)
  rw [Set.ncard_singleton] at hsum
  have e1 : Nat.card ↥(({i} : Set V)ᶜ) = ({i} : Set V)ᶜ.ncard :=
    Nat.card_coe_set_eq _
  haveI : Nonempty V := ⟨i⟩
  have hpos : 0 < Nat.card V := Nat.card_pos
  omega

/-- Every acyclic quiver is in `B'`. -/
theorem banff'_of_acyclic {W : Type} [Fintype W] {R : ClusterQuiver W}
    (hR : R.Acyclic) : IsBanff' W R := by
  suffices h : ∀ n : ℕ, ∀ (W : Type) [Fintype W], Nat.card W = n →
      ∀ R : ClusterQuiver W, R.Acyclic → IsBanff' W R by
    exact h (Nat.card W) W rfl R hR
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro W _ hcard R hR
      by_cases hno : ∀ i j, ¬ R.Arrow i j
      · exact IsBanff'.noArrows hno
      · push Not at hno
        obtain ⟨i, j, hij, hi⟩ := exists_source_arrow_of_acyclic hR hno
        refine IsBanff'.sourceSink hij (Or.inl hi) ?_ ?_
        · exact ih _ (hcard ▸ card_delete_lt i) _ rfl _
            (acyclic_delete hR i)
        · exact ih _ (hcard ▸ card_delete_lt j) _ rfl _
            (acyclic_delete hR j)

/-- A nonempty acyclic quiver has a source. -/
theorem exists_source_of_acyclic [Nonempty V] (hQ : Q.Acyclic) :
    ∃ i, Q.Source i := by
  by_cases hex : ∃ i j, Q.Arrow i j
  · obtain ⟨i, -, -, hi⟩ := exists_source_arrow_of_acyclic hQ hex
    exact ⟨i, hi⟩
  · push Not at hex
    obtain ⟨i⟩ := ‹Nonempty V›
    exact ⟨i, fun a => hex a i⟩

/-- A nonempty acyclic quiver has a sink. -/
theorem exists_sink_of_acyclic [Nonempty V] (hQ : Q.Acyclic) :
    ∃ i, Q.Sink i := by
  by_cases hex : ∃ i j, Q.Arrow i j
  · obtain ⟨-, j, -, hj⟩ := exists_sink_arrow_of_acyclic hQ hex
    exact ⟨j, hj⟩
  · push Not at hex
    obtain ⟨i⟩ := ‹Nonempty V›
    exact ⟨i, fun a => hex i a⟩

/-- If no vertex of `s` lies on a directed cycle, the induced subquiver on
`s` is acyclic. -/
theorem acyclic_restrict_of_forall_not_transGen {s : Set V}
    (h : ∀ a ∈ s, ¬ Relation.TransGen Q.Arrow a a) :
    (Q.restrict s).Acyclic := by
  intro i hi
  apply h i i.2
  have key : ∀ {a : s}, Relation.TransGen (Q.restrict s).Arrow i a →
      Relation.TransGen Q.Arrow i a := by
    intro a ha
    induction ha with
    | single h => exact Relation.TransGen.single h
    | tail _ h ih => exact Relation.TransGen.tail ih h
  exact key hi


end Banff
