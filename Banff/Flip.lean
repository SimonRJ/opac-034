module

public import Banff.Acyclic

@[expose] public section

/-!
# Flipping a cut, and mutation/deletion commutation

Flipping a subset `S` of vertices reverses every arrow crossing the cut
`(S, Sᶜ)` and leaves the other arrows unchanged.  Mutating at a source or
sink outside `S` has the effect of moving that vertex into `S` (the arrows
incident to it, and only those, are reversed).  We also record that mutation
at a vertex `k ≠ x` commutes with deletion of `x`, so a sequence of mutations
avoiding `x` induces a mutation sequence on `Q \ {x}`.
-/

namespace Banff

attribute [local instance] Classical.propDecidable

open ClusterQuiver

variable {V : Type} {Q : ClusterQuiver V}

/-- Two cluster quivers with pointwise equal exchange matrices are equal. -/
@[ext]
theorem ClusterQuiver.ext {Q₁ Q₂ : ClusterQuiver V}
    (h : ∀ i j, Q₁.b i j = Q₂.b i j) : Q₁ = Q₂ := by
  cases Q₁
  cases Q₂
  simp only [ClusterQuiver.mk.injEq]
  funext i j
  exact h i j

/-- Flip the cut `(S, Sᶜ)`: reverse every arrow with exactly one endpoint
in `S`, and leave the remaining arrows unchanged. -/
noncomputable def flip (Q : ClusterQuiver V) (S : Set V) : ClusterQuiver V where
  b i j :=
    if (i ∈ S ∧ j ∉ S) ∨ (i ∉ S ∧ j ∈ S) then -Q.b i j else Q.b i j
  skew i j := by
    by_cases h : (i ∈ S ∧ j ∉ S) ∨ (i ∉ S ∧ j ∈ S)
    · have h' : (j ∈ S ∧ i ∉ S) ∨ (j ∉ S ∧ i ∈ S) := by tauto
      rw [ite_eq_left h, ite_eq_left h', Q.skew j i]
      simp
    · have h' : ¬ ((j ∈ S ∧ i ∉ S) ∨ (j ∉ S ∧ i ∈ S)) := by
        intro h'
        apply h
        tauto
      rw [ite_eq_right h, ite_eq_right h']
      exact Q.skew i j

theorem flip_b (S : Set V) (i j : V) :
    (flip Q S).b i j =
      if (i ∈ S ∧ j ∉ S) ∨ (i ∉ S ∧ j ∈ S) then -Q.b i j else Q.b i j :=
  rfl

/-- Across the cut, flipping negates the exchange matrix entry. -/
theorem flip_b_of_cross {S : Set V} {i j : V}
    (h : (i ∈ S ∧ j ∉ S) ∨ (i ∉ S ∧ j ∈ S)) :
    (flip Q S).b i j = -Q.b i j :=
  ite_eq_left h

/-- On one side of the cut, flipping leaves the exchange matrix entry
unchanged. -/
theorem flip_b_of_not_cross {S : Set V} {i j : V}
    (h : ¬ ((i ∈ S ∧ j ∉ S) ∨ (i ∉ S ∧ j ∈ S))) :
    (flip Q S).b i j = Q.b i j :=
  ite_eq_right h

/-- Arrows crossing the cut are reversed by flipping; other arrows are
preserved. -/
theorem arrow_flip_iff {S : Set V} {i j : V} :
    (flip Q S).Arrow i j ↔
      (((i ∈ S ∧ j ∉ S) ∨ (i ∉ S ∧ j ∈ S)) ∧ Q.Arrow j i) ∨
        (¬ ((i ∈ S ∧ j ∉ S) ∨ (i ∉ S ∧ j ∈ S)) ∧ Q.Arrow i j) := by
  unfold ClusterQuiver.Arrow
  rw [flip_b]
  by_cases h : (i ∈ S ∧ j ∉ S) ∨ (i ∉ S ∧ j ∈ S)
  · rw [ite_eq_left h]
    constructor
    · intro hlt
      refine Or.inl ⟨h, ?_⟩
      rw [Q.skew j i]
      omega
    · rintro (⟨-, harr⟩ | ⟨hnot, -⟩)
      · rw [Q.skew j i] at harr
        omega
      · exact absurd h hnot
  · rw [ite_eq_right h]
    constructor
    · intro hlt
      exact Or.inr ⟨h, hlt⟩
    · rintro (⟨hcross, -⟩ | ⟨-, harr⟩)
      · exact absurd hcross h
      · exact harr

/-- Mutating the flipped quiver at a source `k ∉ S` moves `k` across the
cut: the result is the flip of `insert k S`. -/
theorem mutate_flip_of_source {S : Set V} {k : V} (hkS : k ∉ S)
    (hk : (flip Q S).Source k) :
    (flip Q S).mutate k = flip Q (insert k S) := by
  ext i j
  rw [ClusterQuiver.mutate_source_b _ hk, flip_b, flip_b]
  by_cases hi : i = k <;> by_cases hj : j = k <;>
    by_cases hiS : i ∈ S <;> by_cases hjS : j ∈ S <;>
    simp_all [Q.diag]

/-- Mutating the flipped quiver at a sink `k ∉ S` moves `k` across the
cut: the result is the flip of `insert k S`. -/
theorem mutate_flip_of_sink {S : Set V} {k : V} (hkS : k ∉ S)
    (hk : (flip Q S).Sink k) :
    (flip Q S).mutate k = flip Q (insert k S) := by
  ext i j
  rw [ClusterQuiver.mutate_sink_b _ hk, flip_b, flip_b]
  by_cases hi : i = k <;> by_cases hj : j = k <;>
    by_cases hiS : i ∈ S <;> by_cases hjS : j ∈ S <;>
    simp_all [Q.diag]

/-- Mutation at `k` commutes with deletion of a different vertex `x`. -/
theorem mutate_delete_comm {k x : V} (hk : k ≠ x) :
    (Q.mutate k).delete x =
      (Q.delete x).mutate ⟨k, by simpa using hk⟩ := by
  ext ⟨i, -⟩ ⟨j, -⟩
  simp only [ClusterQuiver.delete, ClusterQuiver.restrict_b,
    ClusterQuiver.mutate_b, Subtype.mk.injEq]

/-- A sequence of mutations avoiding `x` induces a mutation sequence on the
deletion `Q \ {x}`. -/
theorem mutEquiv_delete_foldl {x : V} {L : List V}
    (hL : ∀ k ∈ L, k ≠ x) :
    (Q.delete x).MutEquiv
      ((L.foldl (fun R k => R.mutate k) Q).delete x) := by
  induction L generalizing Q with
  | nil => exact ClusterQuiver.mutEquiv_refl _
  | cons k L ih =>
      have hk : k ≠ x := hL k (by simp)
      have hL' : ∀ k' ∈ L, k' ≠ x :=
        fun k' hk' => hL k' (List.mem_cons_of_mem k hk')
      have step : (Q.delete x).MutEquiv ((Q.mutate k).delete x) := by
        rw [mutate_delete_comm hk]
        exact ClusterQuiver.mutEquiv_mutate _ _
      exact ClusterQuiver.MutEquiv.trans _ step
        (ih (Q := Q.mutate k) hL')

end Banff
