module

public import Mathlib.Tactic
public import Mathlib.Order.Extension.Linear

@[expose] public section

/-!
# OPAC-034 and OPAC-035: Banff quivers

Formalisation of Ervin–Jackson, *Answering two OPAC problems involving Banff
quivers*, Algebraic Combinatorics 7 (2024), 853–860 (arXiv:2305.17194),
answering OPAC-034 (`B = B'`) and OPAC-035 (`B ⊆ P`) of Bucher–Machacek.

See `README.md` for statement-fidelity notes.  In brief: a (cluster) quiver on a
finite vertex type `V` is encoded by its skew-symmetric exchange matrix
`b : V → V → ℤ`, where `b i j > 0` means there are `b i j` arrows `i → j`
(no loops and no 2-cycles are automatic from skew-symmetry).  Mutation is the
Fomin–Zelevinsky matrix mutation formula.  The classes `Banff` (B), `Banff'`
(B'), `ClassP` (P) and `ClassP'` (P') are the inductive classes of
Ervin–Jackson Definitions 2.13, 2.14, 2.17, 2.18, written intrinsically
(deletion = restriction to a subtype, triangular extension = a subset whose
cross arrows all point one way).
-/

namespace Banff

attribute [local instance] Classical.propDecidable

/-- A finite cluster quiver on vertex type `V`, encoded by its skew-symmetric
exchange matrix.  `b i j > 0` means `b i j` arrows from `i` to `j`. -/
structure ClusterQuiver (V : Type) where
  b : V → V → ℤ
  skew : ∀ i j, b i j = -b j i

namespace ClusterQuiver

variable {V : Type} (Q : ClusterQuiver V)

theorem diag (i : V) : Q.b i i = 0 := by
  have h := Q.skew i i
  omega

/-- There is at least one arrow `i → j`. -/
def Arrow (i j : V) : Prop := 0 < Q.b i j

theorem arrow_irrefl (i : V) : ¬ Q.Arrow i i := by
  simp [Arrow, Q.diag i]

theorem not_arrow_of_arrow {i j : V} (h : Q.Arrow i j) : ¬ Q.Arrow j i := by
  unfold Arrow at h ⊢
  rw [Q.skew j i]
  omega

/-- `i` is a source: no arrows end at `i`. -/
def Source (i : V) : Prop := ∀ a, ¬ Q.Arrow a i

/-- `i` is a sink: no arrows begin at `i`. -/
def Sink (i : V) : Prop := ∀ a, ¬ Q.Arrow i a

theorem source_iff (i : V) : Q.Source i ↔ ∀ a, Q.b a i ≤ 0 := by
  simp [Source, Arrow]

theorem sink_iff (i : V) : Q.Sink i ↔ ∀ a, Q.b i a ≤ 0 := by
  simp [Sink, Arrow]

/-- Directed reachability by a path of length `≥ 0`. -/
def Reach (i j : V) : Prop := Relation.ReflTransGen Q.Arrow i j

theorem reach_refl (i : V) : Q.Reach i i := Relation.ReflTransGen.refl

theorem reach_trans {i j k : V} (h₁ : Q.Reach i j) (h₂ : Q.Reach j k) :
    Q.Reach i k :=
  Relation.ReflTransGen.trans h₁ h₂

theorem reach_of_arrow {i j : V} (h : Q.Arrow i j) : Q.Reach i j :=
  Relation.ReflTransGen.single h

/-- A quiver is acyclic if it has no directed cycle. -/
def Acyclic : Prop := ∀ i, ¬ Relation.TransGen Q.Arrow i i

theorem acyclic_of_forall_not_arrow (h : ∀ i j, ¬ Q.Arrow i j) : Q.Acyclic := by
  intro i hi
  cases hi with
  | single h' => exact h i i h'
  | tail _ h' => exact h _ i h'

/-- `(i, j)` is a covering pair if `i → j` is an arrow that is not part of any
bi-infinite path (Ervin–Jackson Definition 2.9).  Any bi-infinite path through
`i → j` can be reindexed so that `i` is at position `0` and `j` at position `1`. -/
def CoveringPair (i j : V) : Prop :=
  Q.Arrow i j ∧ ¬ ∃ p : ℤ → V, (∀ n, Q.Arrow (p n) (p (n + 1))) ∧ p 0 = i ∧ p 1 = j

/-- Fomin–Zelevinsky mutation of the exchange matrix at vertex `k`. -/
noncomputable def mutate (k : V) : ClusterQuiver V where
  b i j :=
    if i = k ∨ j = k then -Q.b i j
    else Q.b i j + max (Q.b i k) 0 * max (Q.b k j) 0
      - max (-Q.b i k) 0 * max (-Q.b k j) 0
  skew i j := by
    by_cases h : i = k ∨ j = k
    · have h' : j = k ∨ i = k := h.symm
      simp only [ite_eq_left h, ite_eq_left h', Q.skew i j, neg_neg]
    · have h' : ¬ (j = k ∨ i = k) := fun hh => h hh.symm
      simp only [ite_eq_right h, ite_eq_right h', Q.skew j i, Q.skew j k, Q.skew k i]
      ring

theorem mutate_b (k i j : V) :
    (Q.mutate k).b i j =
      if i = k ∨ j = k then -Q.b i j
      else Q.b i j + max (Q.b i k) 0 * max (Q.b k j) 0
        - max (-Q.b i k) 0 * max (-Q.b k j) 0 :=
  rfl

/-- Mutating at a source only reverses the arrows incident to that vertex:
there are no directed 2-paths through a source, so no arrows are created or
cancelled elsewhere. -/
theorem mutate_source_b {k : V} (hk : Q.Source k) (i j : V) :
    (Q.mutate k).b i j = if i = k ∨ j = k then -Q.b i j else Q.b i j := by
  rw [mutate_b]
  by_cases h : i = k ∨ j = k
  · simp [h]
  · simp only [h, ite_false]
    have h1 : Q.b i k ≤ 0 := (Q.source_iff k).mp hk i
    have h2 : 0 ≤ Q.b k j := by
      by_contra hc
      push Not at hc
      have harr : Q.Arrow j k := by
        unfold Arrow
        rw [Q.skew j k]
        omega
      exact hk j harr
    have e1 : max (Q.b i k) 0 = 0 := max_eq_right h1
    have e2 : max (-Q.b k j) 0 = 0 := max_eq_right (by omega)
    rw [e1, e2]
    ring

/-- Mutating at a sink only reverses the arrows incident to that vertex. -/
theorem mutate_sink_b {k : V} (hk : Q.Sink k) (i j : V) :
    (Q.mutate k).b i j = if i = k ∨ j = k then -Q.b i j else Q.b i j := by
  rw [mutate_b]
  by_cases h : i = k ∨ j = k
  · simp [h]
  · simp only [h, ite_false]
    have h1 : Q.b k j ≤ 0 := (Q.sink_iff k).mp hk j
    have h2 : 0 ≤ Q.b i k := by
      by_contra hc
      push Not at hc
      have harr : Q.Arrow k i := by
        unfold Arrow
        rw [Q.skew k i]
        omega
      exact hk i harr
    have e1 : max (Q.b k j) 0 = 0 := max_eq_right h1
    have e2 : max (-Q.b i k) 0 = 0 := max_eq_right (by omega)
    rw [e1, e2]
    ring

/-- The full subquiver induced by a subset of vertices. -/
def restrict (s : Set V) : ClusterQuiver s where
  b i j := Q.b i j
  skew i j := Q.skew i j

theorem restrict_b (s : Set V) (i j : s) : (Q.restrict s).b i j = Q.b i j := rfl

theorem restrict_arrow (s : Set V) (i j : s) :
    (Q.restrict s).Arrow i j ↔ Q.Arrow i j :=
  Iff.rfl

/-- The full subquiver obtained by deleting vertex `i`, written `Q \ {i}` in
the literature. -/
def delete (i : V) : ClusterQuiver ↥(({i} : Set V)ᶜ) := Q.restrict ({i} : Set V)ᶜ

/-- Mutation equivalence: `Q'` is obtained from `Q` by a finite sequence of
mutations (possibly empty). -/
def MutEquiv (Q' : ClusterQuiver V) : Prop :=
  ∃ L : List V, L.foldl (fun R k => R.mutate k) Q = Q'

theorem mutEquiv_refl : Q.MutEquiv Q := ⟨[], rfl⟩

theorem MutEquiv.trans {Q' Q'' : ClusterQuiver V}
    (h₁ : Q.MutEquiv Q') (h₂ : Q'.MutEquiv Q'') : Q.MutEquiv Q'' := by
  obtain ⟨L₁, rfl⟩ := h₁
  obtain ⟨L₂, h₂⟩ := h₂
  exact ⟨L₁ ++ L₂, by rw [List.foldl_append]; exact h₂⟩

theorem mutEquiv_mutate (k : V) : Q.MutEquiv (Q.mutate k) := ⟨[k], rfl⟩

/-- Cross arrows between `s` and its complement all point the same way, i.e.
`Q` is a triangular extension of `Q.restrict s` and `Q.restrict sᶜ`
(Ervin–Jackson Definition 2.8, written intrinsically). -/
def Triangular (s : Set V) : Prop :=
  (∀ i ∈ s, ∀ j ∉ s, ¬ Q.Arrow j i) ∨ (∀ i ∈ s, ∀ j ∉ s, ¬ Q.Arrow i j)

end ClusterQuiver

open ClusterQuiver

/-- The class `B` of Banff quivers (Ervin–Jackson Definition 2.13): the
smallest class containing the acyclic quivers, closed under mutation
equivalence, and containing any quiver with a covering pair `(i, j)` whose two
deletions `Q \ {i}` and `Q \ {j}` are Banff. -/
inductive IsBanff : (V : Type) → ClusterQuiver V → Prop where
  | acyclic {V : Type} [Fintype V] {Q : ClusterQuiver V} :
      Q.Acyclic → IsBanff V Q
  | mutEquiv {V : Type} [Fintype V] {Q Q' : ClusterQuiver V} :
      IsBanff V Q → Q.MutEquiv Q' → IsBanff V Q'
  | covering {V : Type} [Fintype V] {Q : ClusterQuiver V} {i j : V} :
      Q.CoveringPair i j → IsBanff _ (Q.delete i) → IsBanff _ (Q.delete j) → IsBanff V Q

/-- The class `B'` of Banff prime quivers (Ervin–Jackson Definition 2.14):
the smallest class containing the quivers without arrows, closed under mutation
equivalence, and containing any quiver with an arrow `i → j` where `i` is a
source or `j` is a sink and both deletions are in `B'`. -/
inductive IsBanff' : (V : Type) → ClusterQuiver V → Prop where
  | noArrows {V : Type} [Fintype V] {Q : ClusterQuiver V} :
      (∀ i j, ¬ Q.Arrow i j) → IsBanff' V Q
  | mutEquiv {V : Type} [Fintype V] {Q Q' : ClusterQuiver V} :
      IsBanff' V Q → Q.MutEquiv Q' → IsBanff' V Q'
  | sourceSink {V : Type} [Fintype V] {Q : ClusterQuiver V} {i j : V} :
      Q.Arrow i j → (Q.Source i ∨ Q.Sink j) →
      IsBanff' _ (Q.delete i) → IsBanff' _ (Q.delete j) → IsBanff' V Q

/-- The class `P` (Ervin–Jackson Definition 2.17): the smallest class
containing the trivial one-vertex quiver, closed under mutation equivalence,
and closed under triangular extensions. -/
inductive IsClassP : (V : Type) → ClusterQuiver V → Prop where
  | trivial {V : Type} [Fintype V] [Unique V] {Q : ClusterQuiver V} : IsClassP V Q
  | mutEquiv {V : Type} [Fintype V] {Q Q' : ClusterQuiver V} :
      IsClassP V Q → Q.MutEquiv Q' → IsClassP V Q'
  | triangular {V : Type} [Fintype V] {Q : ClusterQuiver V} {s : Set V} :
      Q.Triangular s → IsClassP _ (Q.restrict s) → IsClassP _ (Q.restrict sᶜ) → IsClassP V Q

/-- The class `P'` (Ervin–Jackson Definition 2.18): the smallest class
containing the trivial one-vertex quiver, closed under mutation equivalence,
and closed under triangular extension with the trivial quiver.  Intrinsically,
the last clause says: if `i` is a source or a sink and `Q \ {i}` is in `P'`,
then `Q` is in `P'` (the new vertex of a triangular extension with a singleton
is a source or a sink, and conversely). -/
inductive IsClassP' : (V : Type) → ClusterQuiver V → Prop where
  | trivial {V : Type} [Fintype V] [Unique V] {Q : ClusterQuiver V} : IsClassP' V Q
  | mutEquiv {V : Type} [Fintype V] {Q Q' : ClusterQuiver V} :
      IsClassP' V Q → Q.MutEquiv Q' → IsClassP' V Q'
  | sourceSink {V : Type} [Fintype V] {Q : ClusterQuiver V} {i : V} :
      (Q.Source i ∨ Q.Sink i) → IsClassP' _ (Q.delete i) → IsClassP' V Q

end Banff
