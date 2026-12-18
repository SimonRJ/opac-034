module

public import Banff.Classes
public import Banff.Sequence

@[expose] public section

/-!
# OPAC-034 and OPAC-035: Banff quivers

Main theorems (Ervin–Jackson, *Answering two OPAC problems involving Banff
quivers*, Algebraic Combinatorics 7 (2024), 853–860):

* **OPAC-034**: `B = B'` — every Banff quiver can be verified using only
  source/sink covering pairs (`banff_eq_banff'`).
* **OPAC-035**: every nonempty Banff quiver is in class `P`
  (`banff_subset_classP`).

The proof of `B ⊆ B'` is by induction on the Banff derivation.  In the
covering-pair case, Lemma 3.2 (`exists_source_or_sink_sequence`) gives a
mutation sequence avoiding `i, j` making `i` a source or `j` a sink; the
deletions of the mutated quiver are mutation-equivalent to the original
deletions (`mutEquiv_delete_foldl`), hence in `B'` by the induction
hypotheses, so the mutated quiver is in `B'`, and mutation equivalence is
symmetric.  OPAC-035 then follows from `B' ⊆ P' ⊆ P`.
-/

namespace Banff

attribute [local instance] Classical.propDecidable

open ClusterQuiver

variable {V : Type} {Q : ClusterQuiver V}

/-- Mutation is an involution. -/
theorem mutate_mutate_self (k : V) : (Q.mutate k).mutate k = Q := by
  ext i j
  by_cases h : i = k ∨ j = k
  · rcases h with rfl | rfl <;> simp [mutate_b]
  · have hi : i ≠ k := fun hh => h (Or.inl hh)
    have hj : j ≠ k := fun hh => h (Or.inr hh)
    have e1 : (Q.mutate k).b i k = -Q.b i k := by
      rw [mutate_b]
      simp
    have e2 : (Q.mutate k).b k j = -Q.b k j := by
      rw [mutate_b]
      simp
    have e0 : (Q.mutate k).b i j =
        Q.b i j + max (Q.b i k) 0 * max (Q.b k j) 0
          - max (-Q.b i k) 0 * max (-Q.b k j) 0 := by
      rw [mutate_b, ite_eq_right h]
    rw [mutate_b, ite_eq_right h, e0, e1, e2]
    simp only [neg_neg]
    ring

/-- Reversing a mutation sequence undoes it. -/
theorem foldl_reverse_foldl (L : List V) (Q : ClusterQuiver V) :
    L.reverse.foldl (fun R k => R.mutate k)
      (L.foldl (fun R k => R.mutate k) Q) = Q := by
  induction L generalizing Q with
  | nil => rfl
  | cons k L ih =>
      simp only [List.foldl_cons, List.reverse_cons, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
      rw [ih]
      exact mutate_mutate_self k

/-- Mutation equivalence is symmetric. -/
theorem MutEquiv.symm {Q' : ClusterQuiver V} (h : Q.MutEquiv Q') :
    Q'.MutEquiv Q := by
  obtain ⟨L, hL⟩ := h
  exact ⟨L.reverse, by rw [← hL]; exact foldl_reverse_foldl L Q⟩

/-- **`B ⊆ B'`** (the hard inclusion of Ervin–Jackson Theorem 3.3). -/
theorem banff_subset_banff' {W : Type} {R : ClusterQuiver W}
    (h : IsBanff W R) : IsBanff' W R :=
  IsBanff.rec (motive := fun W R _ => IsBanff' W R)
    (fun hacyc => banff'_of_acyclic hacyc)
    (fun _ hmut ih => IsBanff'.mutEquiv ih hmut)
    (fun {W} _ {R} {i j} hcov _ _ ih₁ ih₂ => by
      obtain ⟨L, hL, harr, hss⟩ := exists_source_or_sink_sequence hcov
      have hP : IsBanff' W (L.foldl (fun R k => R.mutate k) R) :=
        IsBanff'.sourceSink harr hss
          (IsBanff'.mutEquiv ih₁
            (mutEquiv_delete_foldl (fun k hk => (hL k hk).1)))
          (IsBanff'.mutEquiv ih₂
            (mutEquiv_delete_foldl (fun k hk => (hL k hk).2)))
      exact IsBanff'.mutEquiv hP (MutEquiv.symm ⟨L, rfl⟩))
    h

/-- **OPAC-034**: `B = B'`.  Every Banff quiver can be verified using only
source/sink covering pairs. -/
theorem banff_eq_banff' {W : Type} {R : ClusterQuiver W} :
    IsBanff W R ↔ IsBanff' W R :=
  ⟨banff_subset_banff', banff'_subset_banff⟩

/-- **OPAC-035**: every nonempty Banff quiver is in class `P`.  (Nonempty is
needed: the empty quiver is Banff but `P` is generated from the one-vertex
quiver.) -/
theorem banff_subset_classP {W : Type} [Fintype W] [Nonempty W]
    {R : ClusterQuiver W} (h : IsBanff W R) : IsClassP W R :=
  classP'_subset_classP (banff'_subset_classP' (banff_subset_banff' h))

end Banff
